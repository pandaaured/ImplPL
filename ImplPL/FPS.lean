/- 
The namespace for the language FPS: encoding function types, product types, and
sum types. This namespace consists of nested namespaces for the sorts of the language,
the statics, the dynamics, as well as related lemmas and finally the principal safety
results of the language: progress and preservation.
These namespaces are
- Typ (for the Type layer)
- Exp (for the Expression layer)
- Context (for the typing context)
- Statics 
- Dynamics
- Canonical (for the Canonical Forms lemmata for each form)
- Inversion (for the Inversion lemma)
- Substitution (for the Substitution lemma)
- Safety (for Progress and Preservation)
-/
namespace FPS
namespace Typ
inductive t where
  | arrow : t -> t -> t
  | unit : t
  | prod : t -> t -> t
  | void : t
  | sum : t -> t -> t
  deriving DecidableEq, Repr, Inhabited

def aequiv (t1 t2 : t) : Bool := t1 == t2
end Typ

-- The layer for the sort of expressions.
namespace Exp
inductive e where 
  | bv : Nat -> e
  | fv : String -> e
  | lam : Typ.t -> e -> e
  | ap : e -> e -> e
  | triv : e
  | pair : e -> e -> e
  | prL : e -> e
  | prR : e -> e
  | absurd : Typ.t -> e -> e
  | inL : Typ.t -> Typ.t -> e -> e
  | inR : Typ.t -> Typ.t -> e -> e
  | case : Typ.t -> e -> e -> e -> e
  deriving DecidableEq, Repr, Inhabited

inductive View where
  | var : String -> View
  | lam : Typ.t -> String -> e -> View 
  | ap : e -> e -> View
  | triv : View
  | pair : e -> e -> View
  | prL : e -> View
  | prR : e -> View
  | absurd : Typ.t -> e -> View
  | inL : Typ.t -> Typ.t -> e -> View
  | inR : Typ.t -> Typ.t -> e -> View
  | case : Typ.t -> e -> String -> e -> String -> e -> View
  deriving Inhabited

private def freshName (base : String) : StateT Nat Id String := do
  let n ←  get
  modify (· + 1)
  return base ++ toString n

private def bind (x : String) (i : Nat) : e →  e
  | .fv y         => if x == y then .bv i else .fv y
  | .bv k         => .bv k
  | .lam τ body   => .lam τ (bind x (i+1) body)
  | .ap t u       => .ap (bind x i t) (bind x i u)
  | .triv         => .triv
  | .pair t u     => .pair (bind x i t) (bind x i u)
  | .prL t        => .prL (bind x i t)
  | .prR t        => .prR (bind x i t)
  | .absurd τ t   => .absurd τ (bind x i t)
  | .inL τ1 τ2 t  => .inL τ1 τ2 (bind x i t)
  | .inR τ1 τ2 t  => .inR τ1 τ2 (bind x i t)
  | .case τ t l r => .case τ (bind x i t) (bind x (i+1) l) (bind x (i+1) r)

private def unbind (x : String) (i : Nat) : e →  e
  | .fv y         => .fv y
  | .bv k         => if k == i then .fv x else .bv k
  | .lam τ body   => .lam τ (unbind x (i+1) body)
  | .ap t u       => .ap (unbind x i t) (unbind x i u)
  | .triv         => .triv
  | .pair t u     => .pair (unbind x i t) (unbind x i u)
  | .prL t        => .prL (unbind x i t)
  | .prR t        => .prR (unbind x i t)
  | .absurd τ t   => .absurd τ (unbind x i t)
  | .inL τ1 τ2 t  => .inL τ1 τ2 (unbind x i t)
  | .inR τ1 τ2 t  => .inR τ1 τ2 (unbind x i t)
  | .case τ t l r => 
    .case τ (unbind x i t) (unbind x (i+1) l) (unbind x (i+1) r)

def into : View -> e 
  | .var x => .fv x
  | .lam τ x body => .lam τ (bind x 0 body)
  | .ap t u => .ap t u
  | .triv => .triv
  | .pair t u => .pair t u
  | .prL t => .prL t
  | .prR t => .prR t
  | .absurd τ t => .absurd τ t
  | .inL τ1 τ2 t => .inL τ1 τ2 t
  | .inR τ1 τ2 t => .inR τ1 τ2 t
  | .case τ t x l y r => .case τ t (bind x 0 l) (bind y 0 r)

def out : e →  StateT Nat Id View
  | .fv x => return .var x
  | .lam τ body => do
    let x ←  freshName "x"
    return .lam τ x (unbind x 0 body)
  | .ap t u => return .ap t u
  | .triv => return .triv
  | .pair t u => return .pair t u
  | .prL t => return .prL t
  | .prR t => return .prR t
  | .absurd τ t => return .absurd τ t
  | .inL τ1 τ2 t => return .inL τ1 τ2 t
  | .inR τ1 τ2 t => return .inR τ1 τ2 t
  | .case τ t l r => do
    let x ←  freshName "x"
    let y ←  freshName "x"
    return .case τ t x (unbind x 0 l) y (unbind y 0 r)
  | .bv _ => unreachable!

def aequiv (e1 e2 : e) : Bool := e1 == e2

def subst (x : String) (s : e) : e -> e
  | .fv y         => if x == y then s else .fv y
  | .bv k         => .bv k
  | .lam τ body   => .lam τ (subst x s body)
  | .ap t u       => .ap (subst x s t) (subst x s u)
  | .triv         => .triv
  | .pair t u     => .pair (subst x s t) (subst x s u)
  | .prL t        => .prL (subst x s t)
  | .prR t        => .prR (subst x s t)
  | .absurd τ t   => .absurd τ (subst x s t)
  | .inL τ1 τ2 t  => .inL τ1 τ2 (subst x s t)
  | .inR τ1 τ2 t  => .inR τ1 τ2 (subst x s t)
  | .case τ t l r => .case τ (subst x s t) (subst x s l) (subst x s r)
end Exp

def Context := String -> Option Typ.t 

namespace Context -- The functions we define on Context
def empty : Context := fun _ => none

def extend (Γ : Context) (x : String) (τ : Typ.t) : Context :=
  fun y => if x == y then some τ else Γ y

def lookup (Γ : Context) (x : String) : Option Typ.t := Γ x

notation Γ " , " x " typesTo " τ => Context.extend Γ x τ
end Context

namespace Statics
open Context Exp Typ
inductive TypeError where
  | elim : String -> Exp.e -> Typ.t -> TypeError
  | check : Exp.e -> Typ.t -> Typ.t -> TypeError
  deriving Inhabited

-- Computational type inference.
partial def inferType (Γ : Context) (exp : Exp.e) : Except TypeError Typ.t := do
  match (Exp.out exp).run' 0 with 
  | .var x =>
    match Γ.lookup x with
    | some τ => return τ
    | none => throw (.elim "Unbound variable" exp .unit)
  | .lam τ1 x body => 
    let τ2 <- inferType (Γ, x typesTo τ1) body
    return .arrow τ1 τ2
  | .ap e1 e2 => 
    match <- inferType Γ e1 with
    | .arrow τ1 τ2 =>
      let τ <- inferType Γ e2
      if τ == τ1 then return τ2
      else throw (.elim "Argument type mismatch" e2 τ1)
    | τ => throw (.elim "Not an arrow type" e1 τ)
  | .triv => return .unit
  | .pair e1 e2 =>
    return .prod (<- inferType Γ e1) (<- inferType Γ e2)
  | .prL e => 
    match <- inferType Γ e with
    | .prod _ τ1 => return τ1
    | τ => throw (.elim "Not a product type" e τ)
  | .prR e =>
    match <- inferType Γ e with
    | .prod _ τ2 => return τ2
    | τ => throw (.elim "Not a product type" e τ)
  | .absurd τ e =>
    match <- inferType Γ e with
    | .void => return τ 
    | τ' => throw (.elim "How do you have an uninhabitably-typed expression..?" e τ')
  | .inL τ1 τ2 e =>
    let τ <- inferType Γ e
    if τ == τ1 then return .sum τ1 τ2
    else throw (.check e τ1 τ)
  | .inR τ1 τ2 e =>
    let τ <- inferType Γ e
    if τ == τ2 then return .sum τ1 τ2
    else throw (.check e τ2 τ)
  | .case τ e x e1 y e2 =>
    match ←  inferType Γ e with
    | .sum τ1 τ2 =>
      let τ1' ← inferType (Γ.extend x τ1) e1
      let τ2' ← inferType (Γ.extend y τ2) e2
      if τ1' == τ && τ2' == τ then return τ
      else throw (.elim "Case branches don't match types" e τ)
    | τ' => throw (.elim "Not a sum type" e τ')

def checkType (Γ : Context) (e : Exp.e) (τ : Typ.t) : Except TypeError Unit := do
  let τ' <- inferType Γ e
  if τ == τ' then return ()
  else throw (.check e τ τ')

-- Propositional type inference.
inductive HasType : Context →  Exp.e →  Typ.t →  Prop where
  | var : Γ.lookup x = some τ →  HasType Γ (.fv x) τ
  | lam : (∀ x, HasType (Γ.extend x τ1) (Exp.unbind x 0 body) τ2) →
          HasType Γ (.lam τ1 body) (.arrow τ1 τ2)
  | ap  : HasType Γ e1 (.arrow τ1 τ2) →  HasType Γ e2 τ1 →  HasType Γ (.ap e1 e2) τ2
  | triv : HasType Γ .triv .unit
  | pair : HasType Γ e1 τ1 →  HasType Γ e2 τ2 →  HasType Γ (.pair e1 e2) (.prod τ1 τ2)
  | prL {e : Exp.e} : HasType Γ e (.prod τ1 τ2) →  HasType Γ (.prL e) τ1
  | prR {e : Exp.e} : HasType Γ e (.prod τ1 τ2) →  HasType Γ (.prR e) τ2
  | absurd {e : Exp.e} : HasType Γ e .void →  HasType Γ (.absurd τ e) τ
  | inL {e : Exp.e} : HasType Γ e τ1 →  HasType Γ (.inL τ1 τ2 e) (.sum τ1 τ2)
  | inR {e : Exp.e} : HasType Γ e τ2 →  HasType Γ (.inR τ1 τ2 e) (.sum τ1 τ2)
  | case {e : Exp.e} : HasType Γ e (.sum τ1 τ2) →
           (∀ x, HasType (Γ.extend x τ1) (Exp.unbind x 0 l) τ) →
           (∀ x, HasType (Γ.extend x τ2) (Exp.unbind x 0 r) τ) →
           HasType Γ (.case τ e l r) τ
end Statics

-- We implement the Dynamics of PSF here.
namespace Dynamics
-- judgement e val
inductive Val : Exp.e -> Prop where
  | lam : Val (Exp.into (.lam τ x e))
  | triv : Val .triv
  | pair : Val e1 -> Val e2 -> Val (.pair e1 e2)
  | inL : Val e -> Val (.inL τ1 τ2 e)
  | inR : Val e -> Val (.inR τ1 τ2 e)

-- judgement e ↦  e'
inductive Step : Exp.e -> Exp.e -> Prop where
  | beta : Val e2 -> Step (.ap (Exp.into (.lam τ x body)) e2)
                          (Exp.subst x e2 body)
  | ap1 : Step e1 e1' -> Step (.ap e1 e2) (.ap e1' e2)
  | ap2 : Val e1 -> Step e2 e2' -> Step (.ap e1 e2) (.ap e1 e2')
  | prL : Val e -> Step (.prL (.pair e1 e2)) e1
  | prR : Val e -> Step (.prR (.pair e1 e2)) e2
  | case : Val e -> Step (.case τ (Exp.into (.inL τ1 τ2 e)) l r)
                         (Exp.subst x e l)
end Dynamics

namespace Canonical
open Statics Context Dynamics
theorem UnitForm : Val e →  HasType .empty e .unit →  e = .triv := by
  intro value type
  cases value with
  | triv => rfl
  | lam => cases type 
  | pair => cases type 
  | inL => cases type
  | inR => cases type

theorem ArrowForm : Val e -> HasType .empty e (.arrow τ1 τ2) ->
  ∃ x body, e = Exp.into (.lam τ1 x body) := by
    intro value type
    cases value with
  | triv => cases type
  | lam => cases type
           apply Exists.intro
           apply Exists.intro
           rfl
  | pair => cases type 
  | inL => cases type
  | inR => cases type

theorem ProductForm : Val e -> HasType .empty e (.prod τ1 τ2) ->
  ∃ e1 e2, e = .pair e1 e2 ∧ Val e1 ∧ Val e2 := by
    intro value type
    cases value with
    | lam => cases type
    | triv => cases type
    | pair => cases type
              apply Exists.intro
              apply Exists.intro
              constructor
              . rfl
              constructor
              . assumption
              . assumption
    | inL => cases type
    | inR => cases type

theorem SumForm : Val e -> HasType .empty e (.sum τ1 τ2) -> 
  (∃ v, e = .inL τ1 τ2 v ∧ Val v) ∨ (∃ v, e = .inR τ1 τ2 v ∧ Val v) := by
    intro value type
    cases value with
    | lam => cases type
    | triv => cases type
    | pair => cases type
    | inL => cases type
             apply Or.inl
             apply Exists.intro
             constructor
             . rfl
             . assumption
    | inR => cases type
             apply Or.inr
             apply Exists.intro
             constructor 
             . rfl
             . assumption

theorem VoidForm : Val e -> HasType .empty e .void -> False := by
  intro value type
  cases value with
  | lam => cases type
  | triv => cases type
  | pair => cases type
  | inL => cases type
  | inR => cases type
end Canonical

namespace Inversion
open Statics
theorem Pair {Γ e1 e2 τ1 τ2} : HasType Γ (.pair e1 e2) τ ->
  τ = .prod τ1 τ2 ∧ HasType Γ e1 τ1 ∧ HasType Γ e2 τ2 := by
    intro hasPairType
    constructor
    sorry
    constructor
    sorry
    sorry
end Inversion

namespace Substitution
end Substitution

namespace Safety
open Statics Context Dynamics Canonical
theorem progress {e : Exp.e} {τ : Typ.t} : HasType .empty e τ -> Val e ∨ ∃ e', Step e e' := by 
  intro a
  cases τ with
  | arrow => sorry
  | unit => sorry
  | prod => sorry
  | sum => sorry
  | void => sorry

theorem preservation : HasType .empty e τ -> Step e e' -> HasType .empty e' τ := by 
  sorry
end Safety

end FPS

