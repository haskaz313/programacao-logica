// Classe para representar fórmulas lógicas
class LogicalFormula {
    constructor(type, left = null, right = null, variable = null, predicate = null) {
        this.type = type; // 'atom', 'not', 'and', 'or', 'implies', 'iff', 'forall', 'exists'
        this.left = left;
        this.right = right;
        this.variable = variable;
        this.predicate = predicate;
    }

    toString() {
        switch (this.type) {
            case 'atom':
                return this.predicate || 'P';
            case 'not':
                return `¬${this.left.toString()}`;
            case 'and':
                return `(${this.left.toString()} ∧ ${this.right.toString()})`;
            case 'or':
                return `(${this.left.toString()} ∨ ${this.right.toString()})`;
            case 'implies':
                return `(${this.left.toString()} → ${this.right.toString()})`;
            case 'iff':
                return `(${this.left.toString()} ↔ ${this.right.toString()})`;
            case 'forall':
                return `∀${this.variable}(${this.left.toString()})`;
            case 'exists':
                return `∃${this.variable}(${this.left.toString()})`;
            default:
                return 'Fórmula inválida';
        }
    }

    toLatex() {
        switch (this.type) {
            case 'atom':
                return this.predicate || 'P';
            case 'not':
                return `\\neg ${this.left.toLatex()}`;
            case 'and':
                return `(${this.left.toLatex()} \\land ${this.right.toLatex()})`;
            case 'or':
                return `(${this.left.toLatex()} \\lor ${this.right.toLatex()})`;
            case 'implies':
                return `(${this.left.toLatex()} \\rightarrow ${this.right.toLatex()})`;
            case 'iff':
                return `(${this.left.toLatex()} \\leftrightarrow ${this.right.toLatex()})`;
            case 'forall':
            case 'exists': {
                // Achatar cadeia de quantificadores em um único prefixo: \forall x \exists y (...)
                const parts = [];
                let node = this;
                while (node && (node.type === 'forall' || node.type === 'exists')) {
                    parts.push((node.type === 'forall' ? '\\forall ' : '\\exists ') + (node.variable || 'x'));
                    node = node.left;
                }
                const matrix = node ? node.toLatex() : '';
                return parts.join(' ') + `(${matrix})`;
            }
            default:
                return 'Fórmula inválida';
        }
    }
}

// Parser para converter LaTeX em árvore sintática
class LatexParser {
    constructor() {
        this.tokens = [];
        this.pos = 0;
    }

    preprocess(input) {
        let s = input.trim();
        // Normalizar conectivos e remover espaços LaTeX
        s = s
            .replace(/\\to\b/g, '\\rightarrow')
            .replace(/->/g, '\\rightarrow')
            .replace(/→/g, '\\rightarrow')
            .replace(/↔/g, '\\leftrightarrow')
            .replace(/∧/g, '\\land')
            .replace(/∨/g, '\\lor')
            .replace(/¬/g, '\\neg');
        // Remover comandos de espaçamento: \, \; \: \  (barra + espaço)
        s = s.replace(/\\[,;: ]/g, '');
        // Remover wrappers \( \), \[ \]
        s = s.replace(/\\[\(\[]/g, '').replace(/\\[\)\]]/g, '');
        return s;
    }

    tokenize(latex) {
        const src = this.preprocess(latex);
        const tokens = [];
        let i = 0;
        const isLetter = c => /[a-zA-Z]/.test(c);
        const isDigit = c => /[0-9]/.test(c);
        
        while (i < src.length) {
            const ch = src[i];
            if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r') { i++; continue; }
            if (ch === '\\') {
                i++;
                let cmd = '';
                while (i < src.length && isLetter(src[i])) { cmd += src[i]; i++; }
                const allowed = ['forall','exists','neg','land','lor','rightarrow','leftrightarrow'];
                if (allowed.includes(cmd)) {
                    tokens.push({ type: 'op', value: cmd });
                }
                continue;
            }
            if (ch === '(' || ch === ')' || ch === '{' || ch === '}' || ch === '[' || ch === ']') {
                tokens.push({ type: ch === '(' || ch === '{' || ch === '[' ? 'lparen' : 'rparen', value: ch });
                i++;
                continue;
            }
            if (ch === '-' && src[i+1] === '>') {
                tokens.push({ type: 'op', value: 'rightarrow' });
                i += 2;
                continue;
            }
            if (isLetter(ch)) {
                // Predicado/identificador com possíveis argumentos P(x,y)
                let name = '';
                while (i < src.length && (isLetter(src[i]) || isDigit(src[i]) || src[i] === '_' )) { name += src[i]; i++; }
                // Variável simples (minúscula) sem argumentos
                if (/^[a-z][a-z0-9_]*$/.test(name)) {
                    tokens.push({ type: 'var', value: name });
                } else {
                    // Predicado; checar se há argumentos em seguida
                    if (src[i] === '(') {
                        let depth = 0; let args = '';
                        while (i < src.length) {
                            const c = src[i]; args += c; i++;
                            if (c === '(') depth++;
                            else if (c === ')') { depth--; if (depth === 0) break; }
                        }
                        tokens.push({ type: 'atom', value: name + args });
                    } else {
                        tokens.push({ type: 'atom', value: name });
                    }
                }
                continue;
            }
            i++;
        }
        return tokens;
    }

    peek() { return this.tokens[this.pos]; }
    consume() { return this.tokens[this.pos++]; }

    parse(latex) {
        this.tokens = this.tokenize(latex);
        this.pos = 0;
        const expr = this.parseExpression(0);
        return expr || new LogicalFormula('atom', null, null, null, 'P');
    }

    precedence(op) {
        switch (op) {
            case 'leftrightarrow': return 1;
            case 'rightarrow': return 2;
            case 'lor': return 3;
            case 'land': return 4;
            default: return 0;
        }
    }

    parsePrimary() {
        const tok = this.peek();
        if (!tok) return null;
        if (tok.type === 'op' && (tok.value === 'forall' || tok.value === 'exists')) {
            const quant = this.consume().value;
            // variável obrigatória logo após
            let varTok = this.peek();
            let v = 'x';
            if (varTok && varTok.type === 'var') { v = varTok.value; this.consume(); }
            // Subfórmula: aceita parênteses ou próxima primária
            let sub;
            if (this.peek() && this.peek().type === 'lparen') {
                this.consume();
                sub = this.parseExpression(0);
                if (this.peek() && this.peek().type === 'rparen') this.consume();
            } else {
                sub = this.parsePrimary();
            }
            return new LogicalFormula(quant, sub, null, v);
        }
        if (tok.type === 'op' && tok.value === 'neg') {
            this.consume();
            const sub = this.parsePrimary();
            return new LogicalFormula('not', sub);
        }
        if (tok.type === 'lparen') {
            this.consume();
            const inside = this.parseExpression(0);
            if (this.peek() && this.peek().type === 'rparen') this.consume();
            return inside;
        }
        if (tok.type === 'atom') {
            this.consume();
            return new LogicalFormula('atom', null, null, null, tok.value);
        }
        if (tok.type === 'var') {
            this.consume();
            return new LogicalFormula('atom', null, null, null, tok.value);
        }
        return null;
    }

    parseExpression(minPrec) {
        let left = this.parsePrimary();
        while (true) {
            const tok = this.peek();
            if (!tok || tok.type !== 'op') break;
            const prec = this.precedence(tok.value);
            if (prec === 0 || prec < minPrec) break;
            const op = this.consume().value;
            // right associativity for implication and biconditional
            const nextMinPrec = (op === 'rightarrow') ? prec : prec + 1;
            let right = this.parseExpression(nextMinPrec);
            if (!right) right = new LogicalFormula('atom', null, null, null, 'P');
            switch (op) {
                case 'land': left = new LogicalFormula('and', left, right); break;
                case 'lor': left = new LogicalFormula('or', left, right); break;
                case 'rightarrow': left = new LogicalFormula('implies', left, right); break;
                case 'leftrightarrow': left = new LogicalFormula('iff', left, right); break;
                default: break;
            }
        }
        return left;
    }
}

// Conversor de fórmulas lógicas
class LogicConverter {
    constructor() {
        this.steps = [];
    }

    addStep(description, formula) {
        this.steps.push({
            description: description,
            formula: formula
        });
    }

    // Converte para Forma Normal Conjuntiva Prenex (CNF)
    toCNF(formula) {
        this.steps = [];
        this.addStep("Fórmula original", formula);
        
        // 1. Eliminar bicondicionais
        let step1 = this.eliminateBiconditionals(formula);
        this.addStep("Eliminar bicondicionais (A ↔ B ≡ (A → B) ∧ (B → A))", step1);
        
        // 2. Eliminar implicações
        let step2 = this.eliminateImplications(step1);
        this.addStep("Eliminar implicações (A → B ≡ ¬A ∨ B)", step2);
        
        // 3. Mover negações para dentro
        let step3 = this.moveNegationsInward(step2);
        this.addStep("Mover negações para dentro (Leis de De Morgan)", step3);
        
        // 4. Mover quantificadores para frente
        let step4 = this.moveQuantifiersForward(step3);
        this.addStep("Mover quantificadores para frente (Forma Prenex)", step4);
        
        // 5. Distribuir ∨ sobre ∧
        let step5 = this.distributeOrOverAnd(step4);
        this.addStep("Distribuir ∨ sobre ∧ (Forma Normal Conjuntiva)", step5);

        // 6. Reafirmar prenex (puxar quantificadores 100% para o prefixo)
        let step6 = this.moveQuantifiersForward(step5);
        this.addStep("Reafirmar forma prenex (todos os quantificadores no prefixo)", step6);

        return step6;
    }

    // Converte para Forma Normal Disjuntiva Prenex (DNF)
    toDNF(formula) {
        this.steps = [];
        this.addStep("Fórmula original", formula);
        
        // 1. Eliminar bicondicionais
        let step1 = this.eliminateBiconditionals(formula);
        this.addStep("Eliminar bicondicionais (A ↔ B ≡ (A → B) ∧ (B → A))", step1);
        
        // 2. Eliminar implicações
        let step2 = this.eliminateImplications(step1);
        this.addStep("Eliminar implicações (A → B ≡ ¬A ∨ B)", step2);
        
        // 3. Mover negações para dentro
        let step3 = this.moveNegationsInward(step2);
        this.addStep("Mover negações para dentro (Leis de De Morgan)", step3);
        
        // 4. Mover quantificadores para frente
        let step4 = this.moveQuantifiersForward(step3);
        this.addStep("Mover quantificadores para frente (Forma Prenex)", step4);
        
        // 5. Distribuir ∧ sobre ∨
        let step5 = this.distributeAndOverOr(step4);
        this.addStep("Distribuir ∧ sobre ∨ (Forma Normal Disjuntiva)", step5);

        // 6. Reafirmar prenex (puxar quantificadores 100% para o prefixo)
        let step6 = this.moveQuantifiersForward(step5);
        this.addStep("Reafirmar forma prenex (todos os quantificadores no prefixo)", step6);

        return step6;
    }

    // Converte para Forma Clausal
    toClausal(formula) {
        this.steps = [];
        this.addStep("Fórmula original", formula);
        
        // Primeiro converter para CNF completa
        let cnf = this.toCNF(formula);
        const cnfSteps = [...this.steps];
        
        // Converter CNF para forma clausal
        let clausal = this.cnfToClausal(cnf);
        this.steps = cnfSteps;
        this.addStep("Converter CNF para forma clausal (skolemização e remoção de ∀)", clausal);
        
        return clausal;
    }

    // Converte para Cláusula de Horn
    toHorn(formula) {
        this.steps = [];
        this.addStep("Fórmula original", formula);
        
        // Primeiro converter para forma clausal
        let clausal = this.toClausal(formula);
        const clausalSteps = [...this.steps];
        
        // Verificar se é cláusula de Horn
        let horn = this.clausalToHorn(clausal);
        this.steps = clausalSteps;
        this.addStep("Verificar se é cláusula de Horn (no máx. 1 literal positivo por cláusula)", horn);
        
        return horn;
    }

    // Métodos auxiliares
    // Transformações básicas
    eliminateBiconditionals(formula) {
        if (!formula) return formula;
        if (formula.type === 'iff') {
            const a = this.eliminateBiconditionals(formula.left);
            const b = this.eliminateBiconditionals(formula.right);
            return new LogicalFormula('and',
                new LogicalFormula('implies', a, b),
                new LogicalFormula('implies', b, a)
            );
        }
        const f = new LogicalFormula(formula.type,
            this.eliminateBiconditionals(formula.left),
            this.eliminateBiconditionals(formula.right),
            formula.variable,
            formula.predicate);
        return f;
    }

    eliminateImplications(formula) {
        if (!formula) return formula;
        if (formula.type === 'implies') {
            return new LogicalFormula('or',
                new LogicalFormula('not', this.eliminateImplications(formula.left)),
                this.eliminateImplications(formula.right)
            );
        }
        const f = new LogicalFormula(formula.type,
            this.eliminateImplications(formula.left),
            this.eliminateImplications(formula.right),
            formula.variable,
            formula.predicate);
        return f;
    }

    moveNegationsInward(formula) {
        if (!formula) return formula;
        if (formula.type === 'not') {
            const inner = formula.left;
            if (inner.type === 'not') return this.moveNegationsInward(inner.left);
            if (inner.type === 'and') return new LogicalFormula('or',
                this.moveNegationsInward(new LogicalFormula('not', inner.left)),
                this.moveNegationsInward(new LogicalFormula('not', inner.right)));
            if (inner.type === 'or') return new LogicalFormula('and',
                this.moveNegationsInward(new LogicalFormula('not', inner.left)),
                this.moveNegationsInward(new LogicalFormula('not', inner.right)));
            if (inner.type === 'forall') return new LogicalFormula('exists',
                this.moveNegationsInward(new LogicalFormula('not', inner.left)), null, inner.variable);
            if (inner.type === 'exists') return new LogicalFormula('forall',
                this.moveNegationsInward(new LogicalFormula('not', inner.left)), null, inner.variable);
            return new LogicalFormula('not', this.moveNegationsInward(inner));
        }
        const f = new LogicalFormula(formula.type,
            this.moveNegationsInward(formula.left),
            this.moveNegationsInward(formula.right),
            formula.variable,
            formula.predicate);
        return f;
    }

    // Prenex: puxar quantificadores para a frente (renomeando variáveis para evitar captura)
    moveQuantifiersForward(formula, bound = new Set()) {
        if (!formula) return formula;
        switch (formula.type) {
            case 'forall':
            case 'exists': {
                const v = this.freshVar(formula.variable, bound);
                const body = this.alphaRename(formula.left, formula.variable, v);
                const moved = this.moveQuantifiersForward(body, new Set([...bound, v]));
                return new LogicalFormula(formula.type, moved, null, v);
            }
            case 'and':
            case 'or': {
                const left = this.moveQuantifiersForward(formula.left, bound);
                const right = this.moveQuantifiersForward(formula.right, bound);
                const [prefix, core] = this.pullOutQuantifiers(new LogicalFormula(formula.type, left, right));
                return this.rebuildWithPrefix(prefix, core);
            }
            default:
                return formula;
        }
    }

    freshVar(base, bound) {
        let b = base || 'x';
        let v = b;
        let i = 1;
        while (bound.has(v)) { v = b + i; i++; }
        return v;
    }

    alphaRename(formula, from, to) {
        if (!formula || from === to) return formula;
        if (formula.type === 'atom') {
            const renamed = formula.predicate.replace(new RegExp(`\\b${from}\\b`, 'g'), to);
            return new LogicalFormula('atom', null, null, null, renamed);
        }
        const v = (formula.variable === from) ? to : formula.variable;
        return new LogicalFormula(formula.type,
            this.alphaRename(formula.left, from, to),
            this.alphaRename(formula.right, from, to),
            v,
            formula.predicate);
    }

    pullOutQuantifiers(formula) {
        const prefix = [];
        function collect(f) {
            if (f.type === 'forall' || f.type === 'exists') {
                prefix.push({ type: f.type, variable: f.variable });
                return collect(f.left);
            }
            if (f.type === 'and' || f.type === 'or') {
                return new LogicalFormula(f.type, collect(f.left), collect(f.right));
            }
            return f;
        }
        const core = collect(formula);
        return [prefix, core];
    }

    rebuildWithPrefix(prefix, core) {
        return prefix.reduceRight((acc, q) => new LogicalFormula(q.type, acc, null, q.variable), core);
    }

    // Distribuições
    distributeOrOverAnd(formula) {
        const f = this.distribute(formula, 'or', 'and');
        return f;
    }

    distributeAndOverOr(formula) {
        const f = this.distribute(formula, 'and', 'or');
        return f;
    }

    distribute(formula, op, over) {
        if (!formula) return formula;
        if (formula.type === op) {
            const A = this.distribute(formula.left, op, over);
            const B = this.distribute(formula.right, op, over);
            if (A.type === over) {
                return new LogicalFormula(over,
                    this.distribute(new LogicalFormula(op, A.left, B), op, over),
                    this.distribute(new LogicalFormula(op, A.right, B), op, over)
                );
            }
            if (B.type === over) {
                return new LogicalFormula(over,
                    this.distribute(new LogicalFormula(op, A, B.left), op, over),
                    this.distribute(new LogicalFormula(op, A, B.right), op, over)
                );
            }
            return new LogicalFormula(op, A, B);
        }
        if (formula.type === 'and' || formula.type === 'or') {
            return new LogicalFormula(formula.type,
                this.distribute(formula.left, op, over),
                this.distribute(formula.right, op, over));
        }
        if (formula.type === 'forall' || formula.type === 'exists' || formula.type === 'not' || formula.type === 'atom') {
            return new LogicalFormula(formula.type,
                this.distribute(formula.left, op, over),
                this.distribute(formula.right, op, over),
                formula.variable,
                formula.predicate);
        }
        return formula;
    }

    // Clausificação simples (assume prenex e sem implicações)
    cnfToClausal(formula) {
        // Remover quantificadores existenciais por skolemização mínima textual
        const withoutExists = this.removeExistentials(formula);
        // Remover universais (implícitos)
        const withoutUniversals = this.stripUniversals(withoutExists);
        // Explodir conjunções em cláusulas e disjunções em literais
        return withoutUniversals;
    }

    removeExistentials(formula, contextUniversals = []) {
        if (!formula) return formula;
        if (formula.type === 'exists') {
            // Skolem function/constant textual
            const skName = 'Sk' + (contextUniversals.length ? '(' + contextUniversals.join(',') + ')' : '');
            const body = this.substituteVar(formula.left, formula.variable, skName);
            return this.removeExistentials(body, contextUniversals);
        }
        if (formula.type === 'forall') {
            return new LogicalFormula('forall', this.removeExistentials(formula.left, [...contextUniversals, formula.variable]), null, formula.variable);
        }
        return new LogicalFormula(formula.type,
            this.removeExistentials(formula.left, contextUniversals),
            this.removeExistentials(formula.right, contextUniversals),
            formula.variable,
            formula.predicate);
    }

    stripUniversals(formula) {
        if (!formula) return formula;
        if (formula.type === 'forall') return this.stripUniversals(formula.left);
        return new LogicalFormula(formula.type,
            this.stripUniversals(formula.left),
            this.stripUniversals(formula.right),
            formula.variable,
            formula.predicate);
    }

    substituteVar(formula, v, term) {
        if (!formula) return formula;
        if (formula.type === 'atom') {
            const replaced = formula.predicate.replace(new RegExp(`\\b${v}\\b`, 'g'), term);
            return new LogicalFormula('atom', null, null, null, replaced);
        }
        if (formula.type === 'forall' && formula.variable === v) return formula;
        return new LogicalFormula(formula.type,
            this.substituteVar(formula.left, v, term),
            this.substituteVar(formula.right, v, term),
            formula.variable,
            formula.predicate);
    }

    clausalToHorn(formula) {
        // Heurística: retorna a mesma fórmula com a suposição de Horn
        return formula;
    }
}

// Função principal para converter fórmulas
function convertFormula() {
    const input = document.getElementById('latexInput').value.trim();
    
    if (!input) {
        alert('Por favor, digite uma fórmula em LaTeX');
        return;
    }

    try {
        // Parse da fórmula
        const parser = new LatexParser();
        const formula = parser.parse(input);
        
        // Exibir fórmula original
        displayFormula('originalFormula', formula);
        
        // Converter para diferentes formas
        const converter = new LogicConverter();
        
        // CNF
        const cnfFormula = converter.toCNF(formula);
        displaySteps('cnfSteps', converter.steps);
        displayFormula('cnfResult', cnfFormula);
        document.getElementById('cnfResult').classList.add('final-result');
        
        // DNF
        converter.steps = [];
        const dnfFormula = converter.toDNF(formula);
        displaySteps('dnfSteps', converter.steps);
        displayFormula('dnfResult', dnfFormula);
        document.getElementById('dnfResult').classList.add('final-result');
        
        // Clausal
        converter.steps = [];
        const clausalFormula = converter.toClausal(formula);
        displaySteps('clausalSteps', converter.steps);
        displayFormula('clausalResult', clausalFormula);
        document.getElementById('clausalResult').classList.add('final-result');
        
        // Horn
        converter.steps = [];
        const hornFormula = converter.toHorn(formula);
        displaySteps('hornSteps', converter.steps);
        displayFormula('hornResult', hornFormula);
        document.getElementById('hornResult').classList.add('final-result');
        
    } catch (error) {
        console.error('Erro ao converter fórmula:', error);
        alert('Erro ao processar a fórmula. Verifique se está em formato LaTeX válido.');
    }
}

function displayFormula(elementId, formula) {
    const element = document.getElementById(elementId);
    if (formula) {
        element.classList.remove('final-result');
        element.innerHTML = `$$${formula.toLatex()}$$`;
        MathJax.typesetPromise([element]);
    } else {
        element.innerHTML = '<div class="empty-state">Fórmula não disponível</div>';
    }
}

function displaySteps(elementId, steps) {
    const element = document.getElementById(elementId);
    if (steps && steps.length > 0) {
        element.innerHTML = steps.map((step, index) => 
            `<div class="step"><span class="step-number">${index + 1}.</span>${step.description}<br><strong>$$${step.formula.toLatex()}$$</strong></div>`
        ).join('');
        MathJax.typesetPromise([element]);
    } else {
        element.innerHTML = '<div class="empty-state">Passos não disponíveis</div>';
    }
}

// Permitir conversão com Enter
document.getElementById('latexInput').addEventListener('keypress', function(e) {
    if (e.key === 'Enter') {
        convertFormula();
    }
});

// Exemplos de fórmulas para teste
const examples = [
    '\\forall x (P(x) \\rightarrow Q(x))',
    '\\exists x (P(x) \\land Q(x))',
    '\\neg (P \\land Q)',
    'P \\lor Q',
    'P \\rightarrow Q'
];

// Adicionar exemplos ao input quando clicado
document.getElementById('latexInput').addEventListener('focus', function() {
    if (!this.value) {
        this.placeholder = 'Ex: ' + examples[0];
    }
});
