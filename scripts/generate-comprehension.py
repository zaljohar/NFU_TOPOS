from pathlib import Path
# generate fully explicit syntax and type assignments, not a metatheoretic comprehension oracle
v=lambda x: ('v',x)
p=lambda a,b: ('p',a,b)
eq=lambda a,b: ('eq',a,b)
m=lambda a,b: ('mem',a,b)
neg=lambda a: ('neg',a)
con=lambda *a: a[0] if len(a)==1 else ('con',a[0],con(*a[1:]))
dis=lambda a,b: ('dis',a,b)
imp=lambda a,b: ('imp',a,b)
iff=lambda a,b: con(imp(a,b),imp(b,a))
ex=lambda names,a: a if not names else ('ex',names[0],ex(names[1:],a))
all_=lambda names,a: a if not names else ('all',names[0],all_(names[1:],a))
M=lambda a,b: m(v(a),v(b))
G=lambda a,b,r: m(p(v(a),v(b)),v(r))
P=lambda a,b: p(v(a),v(b))
Z=lambda a,b: eq(v('z'),P(a,b))
# params list with levels; all bound variables type zero
lemmas=[]
def add(name,params,formula): lemmas.append((name,params,formula))
def pp(*names): return [(n,1) for n in names]
def ep(*names): return [(n,0) for n in names]
add('empty',[],neg(eq(v('z'),v('z'))))
add('singleton',ep('a'),eq(v('z'),v('a')))
add('two',ep('a','b'),dis(eq(v('z'),v('a')),eq(v('z'),v('b'))))
add('encode',pp('r','lA','lB'),ex(['a','b','u','w'],con(G('a','b','r'),G('a','u','lA'),G('b','w','lB'),Z('u','w'))))
add('decode',pp('g','lA','lB'),ex(['a','b','u','w'],con(G('u','w','g'),G('a','u','lA'),G('b','w','lB'),Z('a','b'))))
add('id',pp('A'),ex(['a'],con(M('a','A'),Z('a','a'))))
add('comp',pp('f','g'),ex(['a','b','c'],con(G('a','b','f'),G('b','c','g'),Z('a','c'))))
add('constant',pp('A')+ep('c'),ex(['a'],con(M('a','A'),Z('a','c'))))
add('prod',pp('lA','lB'),ex(['a','b','u','w'],con(G('a','u','lA'),G('b','w','lB'),Z('u','w'))))
add('fst',pp('lA','lB'),ex(['a','b','u','w'],con(G('a','u','lA'),G('b','w','lB'),eq(v('z'),p(P('u','w'),v('a'))))))
add('snd',pp('lA','lB'),ex(['a','b','u','w'],con(G('a','u','lA'),G('b','w','lB'),eq(v('z'),p(P('u','w'),v('b'))))))
add('pairing',pp('f','g','lA','lB'),ex(['x','a','b','u','w'],con(G('x','a','f'),G('x','b','g'),G('a','u','lA'),G('b','w','lB'),eq(v('z'),p(v('x'),P('u','w'))))))
add('mediator',pp('f','g','p1','p2'),ex(['x','w','a','b'],con(G('x','a','f'),G('x','b','g'),G('w','a','p1'),G('w','b','p2'),Z('x','w'))))
add('equalizer',pp('A','f','g'),con(M('z','A'),ex(['b'],con(G('z','b','f'),G('z','b','g')))))
img=ex(['b'],G('b','a','r'))
add('inverse_image',pp('f','g'),ex(['x','b','a'],con(G('x','a','f'),G('b','a','g'),Z('x','b'))))
add('mono_diag',pp('A','R','m'),con(M('z','A'),ex(['e'],con(G('e','z','m'),neg(G('e','z','R'))))))
add('diagonal',pp('A','R','g'),con(M('z','A'),neg(ex(['e'],con(G('z','e','g'),G('e','z','R'))))))
add('characteristic',pp('A','r')+ep('yes','no'),ex(['a'],con(M('a','A'),dis(con(img,Z('a','yes')),con(neg(img),Z('a','no'))))))
# row relation, uses same names p1,p2,R
row=lambda e,a,b,q: ex([q],con(G(q,a,'p1'),G(q,b,'p2'),G(e,q,'R')))
functional=lambda e: all_(['a'],imp(M('a','A'),ex(['b'],con(M('b','B'),row(e,'a','b','p'),all_(['c'],imp(con(M('c','B'),row(e,'a','c','pprime')),eq(v('c'),v('b'))))))))
add('functional',pp('A','B','E0','p1','p2','R'),con(M('z','E0'),functional('z')))
add('evaluation',pp('r','s','p1','p2','R'),ex(['q','e','a','b'],con(G('q','e','r'),G('q','a','s'),row('e','a','b','p'),Z('q','b'))))
section=lambda p_,x: ex(['a','b','q'],con(G(p_,'a','p1'),G(p_,'b','p2'),G('q',x,'r'),G('q','a','s'),G('q','b','f')))
add('section',pp('P','p1','p2','r','s','f')+ep('x'),con(M('z','P'),section('z','x')))
add('curry',pp('X','E','P','p1','p2','r','s','f','R'),ex(['x','e'],con(M('x','X'),M('e','E'),all_(['p'],imp(M('p','P'),iff(G('e','p','R'),section('p','x')))),Z('x','e'))))
add('union',pp('A','B'),dis(M('z','A'),M('z','B')))
# write source
out='''import NFUTopos.CategoryLemmas

/- Concrete comprehension instances for the categorical construction. Every
   instance below is an ordinary NFU formula with an explicit stratification. -/
namespace NFUTopos
namespace Formula

def neg (p : Formula) : Formula := .imp p .bot
def con (p q : Formula) : Formula := neg (.imp p (neg q))
def dis (p q : Formula) : Formula := .imp (neg p) q
def ex (i : Nat) (p : Formula) : Formula := neg (.all i (neg p))

@[simp] theorem eval_neg {U : Type u} (N : Signature U) (v : Nat → U) (p : Formula) :
    (neg p).eval N v ↔ ¬ p.eval N v := Iff.rfl
@[simp] theorem eval_con {U : Type u} (N : Signature U) (v : Nat → U) (p q : Formula) :
    (con p q).eval N v ↔ p.eval N v ∧ q.eval N v := by
  classical
  change (¬ (p.eval N v → ¬ q.eval N v)) ↔ _
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun hp => h (fun hpp => False.elim (hp hpp))),
      Classical.byContradiction (fun hq => h (fun _ => hq))⟩
  · intro h hn
    exact hn h.1 h.2
@[simp] theorem eval_dis {U : Type u} (N : Signature U) (v : Nat → U) (p q : Formula) :
    (dis p q).eval N v ↔ p.eval N v ∨ q.eval N v := by
  classical
  change (¬ p.eval N v → q.eval N v) ↔ _
  constructor
  · intro h
    by_cases hp : p.eval N v
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun hh => False.elim (hp hh)) id
@[simp] theorem eval_ex {U : Type u} (N : Signature U) (v : Nat → U) (i : Nat) (p : Formula) :
    (ex i p).eval N v ↔ ∃ x : U, p.eval N (update v i x) := by
  classical
  change (¬ ∀ x : U, ¬ p.eval N (update v i x)) ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (fun x hx => hn ⟨x,hx⟩)
  · rintro ⟨x,hx⟩ h
    exact h x hx
end Formula

namespace Expansion
namespace Instances
variable {U : Type u} {N : Expansion U} (h : N.Axioms)

'''
# avoid u universe binder collision implicit Lean autoImplicit? explicitly declare universe
out=out.replace('namespace NFUTopos\nnamespace Formula','namespace NFUTopos\nuniverse u\nnamespace Formula')
def bound(f):
    if f[0] in ['ex','all']: return [f[1]]+bound(f[2])
    r=[]
    for x in f[1:]:
        if isinstance(x,tuple): r+=bound(x)
    return r
for name,params,formula in lemmas:
    idx={n:i for i,n in enumerate(dict.fromkeys(['z']+[n for n,_ in params]+bound(formula)))}
    levels = {n:l for n,l in params}
    def term_level(a):
        if a[0] == 'v': return levels.get(a[1], 0)
        l, r = term_level(a[1]), term_level(a[2])
        assert l == r, (name, a, l, r)
        return l
    def check(f):
        op = f[0]
        if op in ('eq','mem'):
            a,b = term_level(f[1]), term_level(f[2])
            assert b == a + (op == 'mem'), (name, f, a, b)
        elif op in ('ex','all'):
            assert f[1] not in levels, (name, f[1], 'bound parameter')
            check(f[2])
        elif op == 'neg': check(f[1])
        else: check(f[1]); check(f[2])
    check(formula)
    def t(a): return f'(.var {idx[a[1]]})' if a[0]=='v' else f'(.pair {t(a[1])} {t(a[2])})'
    def fs(f):
        op=f[0]
        if op in ['eq','mem']: return f'(Formula.{op} {t(f[1])} {t(f[2])})'
        if op in ['ex','all']: return f'(Formula.{op} {idx[f[1]]} {fs(f[2])})'
        if op=='neg': return f'(Formula.neg {fs(f[1])})'
        return f'(Formula.{op} {fs(f[1])} {fs(f[2])})'
    def ts(a): return a[1] if a[0]=='v' else f'(N.pair {ts(a[1])} {ts(a[2])})'
    def ps(f):
        op=f[0]
        if op=='eq':return f'{ts(f[1])} = {ts(f[2])}'
        if op=='mem':return f'N.mem {ts(f[1])} {ts(f[2])}'
        if op in ['ex','all']:return f'({"∃" if op=="ex" else "∀"} {f[1]} : U, {ps(f[2])})'
        if op=='neg':return f'¬ ({ps(f[1])})'
        return f'({ps(f[1])} {dict(con="∧",dis="∨",imp="→")[op]} {ps(f[2])})'
    val='fun i => '+''.join(f'if i = {idx[n]} then {n} else ' for n,l in params)+'d'
    lev='fun i => '+''.join(f'if i = {idx[n]} then 1 else ' for n,l in params if l)+'0'
    pnames=' '.join(n for n,_ in params)
    out+=f'''include h in
theorem {name}_instance {f'({pnames} : U)' if pnames else ''} :
    ∃ W, N.isSet W ∧ ∀ z : U, N.mem z W ↔ {ps(formula)} := by
  obtain ⟨d⟩ := h.base.nonempty
  obtain ⟨W, hW, hm⟩ := h.base.comprehension
    {fs(formula)}
    ({lev})
    ({val}) 0 (by simp [Formula.stratified, Formula.neg, Formula.con, Formula.dis, Formula.ex, Term.wellTyped, Term.level])
  refine ⟨W, hW, ?_⟩
  intro z
  simpa [Formula.eval, Term.eval, update] using hm z

'''
out+='end Instances\nend Expansion\nend NFUTopos\n'
Path(__file__).resolve().parents[1].joinpath('NFUTopos/ComprehensionInstances.lean').write_text(out)
print(f"Generated {len(lemmas)} explicit ordinary comprehension instances; independent AST type-level checks passed.")
