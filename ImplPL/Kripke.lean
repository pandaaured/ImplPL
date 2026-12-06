namespace Tait


namespace Typ
inductive t where
  | ans : t
  | unit : t
  | prod : t -> t -> t
  | arrow : t -> t -> t
  deriving DecidableEq, Repr, Inhabited

def aequiv (t1 t2 : t) : Bool := t1 == t2
end Typ

namespace Exp
inductive e where
  | bv : Nat -> e
  | fv : String -> e
  | lam : Typ.t -> e -> e
  | ap : e -> e -> e
  | yes : e
  | no : e
  | triv : e
  | pair : e -> e -> e
  | prL : e -> e
  | prR : e -> e
  deriving DecidableEq, Repr, Inhabited

inductive View where
  | var : String -> View
  | lam : Typ.t -> String -> e -> View
  | ap : e -> e -> View
  | yes : View
  | no : View
  | triv : View
  | pair : e -> e -> View
  | prL : e -> View
  | prR : e -> View
  deriving Inhabited

private def freshName (base : String) : StateT Nat Id String := do
  let n <- get
  modify (· + 1)
  return base ++ toString n

private def bind (x : String) (i : Nat) : e -> e
  | .fv y       => if x == y then .bv i else .fv y
  | .yes        => .yes
  | .no         => .no
  | .bv k       => .bv k
  | .lam τ body => .lam τ (bind x (i+1) body)
  | .ap t u     => .ap (bind x i t) (bind x i u)
  | .triv       => .triv
  | .pair t u   => .pair (bind x i t) (bind x i u)
  | .prL t      => .prL (bind x i t)
  | .prR t      => .prR (bind x i t)

private def unbind (x : String) (i : Nat) : e -> e
  | .fv y => .fv y
  | .bv k => if k == i then .fv x else .bv k
  | .lam τ body => .lam τ (unbind x (i+1) body)
  | .ap t u => .ap (unbind x i t) (unbind x i u)
  | .triv => .triv
  | .yes => .yes
  | .no => .no
  | .pair t u => .pair (unbind x i t) (unbind x i u)
  | .prL t => .prL (unbind x i t)
  | .prR t => .prR (unbind x i t)

def into : View -> e
  | .var x => .fv x
  | .lam τ x body => .lam τ (bind x 0 body)
  | .ap t u => .ap t u
  | .triv => .triv
  | .yes => .yes
  | .no => .no
  | .pair t u => .pair t u
  | .prL t => .prL t
  | .prR t => .prR t

def out : e -> StateT Nat Id View
  | .fv x       => return .var x
  | .lam τ body => do
    let x <- freshName "x"
    return .lam τ x (unbind x 0 body)
  | .ap t u     => return .ap t u
  | .triv       => return .triv
  | .yes        => return .yes
  | .no         => return .no
  | .pair t u   => return .pair t u
  | .prL t      => return .prL t
  | .prR t      => return .prR t
  | .bv _       => unreachable!

def aequiv (e1 e2 : e) : Bool := e1 == e2

def subst (x : String) (s : e) : e -> e
  | .fv y => if x == y then s else .fv y
  | .bv k => .bv k
  | .lam τ body => .lam τ (subst x s body)
  | .ap t u => .ap (subst x s t) (subst x s u)
  | .triv => .triv
  | .yes => .yes
  | .no => .no
  | .pair t u => .pair (subst x s t) (subst x s u)
  | .prL t => .prL (subst x s t)
  | .prR t => .prR (subst x s t)
end Exp

def Context := String -> Option Typ.t

namespace Context
def empty : Context := fun _ => none

def extend (Γ : Context) (x : String) (τ : Typ.t) : Context :=
  fun y => if x == y then some τ else Γ y

def lookup (Γ : Context) (x : String) : Option Typ.t := Γ x

notation Γ " , " x " typesTo " τ => Context.extend Γ x τ
end Context

namespace Statics

inductive TypeError where
  | elim : String -> Exp.e -> Typ.t -> TypeError
  | check : Exp.e -> Typ.t -> Typ.t -> TypeError
  deriving Inhabited

-- derived from page 2 of "How to (Re)Invent Tait's Method, by Robert Harper
inductive HasType : Context -> Exp.e -> Typ.t -> Prop where
  | var : Γ.lookup x = some τ -> HasType Γ (.fv x) τ
  | triv : HasType Γ .triv .unit
  | yes : HasType Γ .yes .ans
  | no : HasType Γ .no .ans
  | lam : (∀ x, HasType (Γ.extend x τ1) (Exp.unbind x 0 body) τ2) -> 
        HasType Γ (.lam τ1 body) (.arrow τ1 τ2)
  | ap : HasType Γ e1 (.arrow τ1 τ2) -> HasType Γ e2 τ1 -> HasType Γ (.ap e1 e2) τ2
  | pair : HasType Γ e1 τ1 -> HasType Γ e2 τ2 -> HasType Γ (.pair e1 e2) (.prod τ1 τ2)
  | prL {e : Exp.e} : HasType Γ e (.prod τ1 τ2) -> HasType Γ (.prL e) τ1
  | prR {e : Exp.e} : HasType Γ e (.prod τ1 τ2) -> HasType Γ (.prR e) τ2
end Statics
