namespace ULC
namespace Term
-- Datatype for terms of the untyped λ-calculus.
-- Note that fv is of type String -> t since we are 
-- using the string to represent the name, even though
-- it is locally nameless.
inductive t where
  | bv : Nat -> t
  | fv : String -> t
  | lam : t -> t
  | ap : t -> t -> t
  deriving DecidableEq

-- Datatype for views of terms. 
inductive View where
  | var : String -> View
  | lam : String -> t -> View
  | ap : t -> t -> View
  deriving Inhabited

def freshName (base : String) : StateT Nat Id String := do
  let n ← get
  modify (· + 1)
  return base ++ toString n

-- Replace the free variable `x` with `bv i`
def bind (x : String) (i : Nat) : t -> t
  | .fv y => if x == y then .bv i else .fv y
  | .bv k => .bv k
  | .lam t => .lam (bind x (i+1) t) -- Increment i under binder
  | .ap t u => .ap (bind x i t) (bind x i u)

-- Replace `bv i` with the free variable `x`
def unbind (x : String) (i : Nat) : t -> t 
  | .fv y => .fv y
  | .bv k => if k == i then .fv x else .bv k
  | .lam t => .lam (unbind x (i + 1) t) -- Increment i under binder
  | .ap t u => .ap (unbind x i t) (unbind x i u)

def into : View -> t
  | .var x => .fv x
  | .lam x body => .lam (bind x 0 body)
  | .ap t u => .ap t u

def out (t' : t) : StateT Nat Id View := do
  match t' with
  | .fv x    => return .var x
  | .lam body =>
    let x ←  freshName "x"
    return .lam x (unbind x 0 body)
  | .ap t' u  => return .ap t' u
  | .bv _    => unreachable! 

def aequiv (t1 t2 : t) : Bool :=
  t1 == t2

def subst (x : String) (s : t) : t -> t
  | .fv y => if x == y then s else .fv y
  | .bv k => .bv k 
  | .lam t => .lam (subst x s t)
  | .ap t u => .ap (subst x s t) (subst x s u)

end Term
end ULC

-- Opening namespace for testing.
open ULC.Term

-- Defining λx.x 
def identity : t := into (.lam "x" (into (.var "x")))
-- Defining λy.y
def identity2 : t := into (.lam "y" (into (.var "y")))

-- #eval aequiv identity identity (are two copies of identity α-equiv?)
#eval aequiv identity identity2 -- is λx.x α-equiv to λy.y?

