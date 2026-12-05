namespace PCF
namespace Typ
inductive t where
  | nat : t 
  | parr : t -> t -> t
  deriving DecidableEq, Repr, Inhabited
end Typ

namespace Exp
inductive e where
  | bv : Nat -> e
  | fv : String -> e
  | zero : e
  | succ : e -> e
  | ifz : e -> e -> e -> e
  | lam : Typ.t -> e -> e
  | ap : e -> e -> e
  | fix : e -> e
end Exp
end PCF
