import FO.Sparse

/-! Streaming operations on the ordered, occupied part of the database. -/
namespace FO.Poly
variable {M R C : Type}

def findKey [DecidableEq M] (x : M) : List (M × R) → Option R
  | [] => none
  | a :: t => if x = a.1 then some a.2 else findKey x t

def putHead (x : M) (v : Option R) (t : List (M × R)) : List (M × R) :=
  match v with
  | none => t
  | some r => (x,r) :: t

def alter [LinearOrder M] (x : M) (v : Option R) : List (M × R) → List (M × R)
  | [] => putHead x v []
  | a :: t =>
    if x < a.1 then putHead x v (a :: t)
    else if x = a.1 then putHead x v t
    else a :: alter x v t

def firstMatch [DecidableEq C] (E : M → R → C) (c : C) : List (M × R) → Option M
  | [] => none
  | a :: t => if E a.1 a.2 = c then some a.1 else firstMatch E c t

end FO.Poly
