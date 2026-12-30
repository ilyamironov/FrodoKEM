import LazyCore

/-! A bit-string dictionary. A terminal can hold a value and have children,
so an address and its strict extensions are independent. Empty subtrees
need no nodes. Updating a branch shares its untouched sibling. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed

inductive Trie (V : Type) where
  | empty
  | node (here : Option V) (zero one : Trie V)

namespace Trie
variable {V : Type}

def here : Trie V → Option V
  | .empty => none
  | .node v _ _ => v

def child : Trie V → Bool → Trie V
  | .empty, _ => .empty
  | .node _ l _, false => l
  | .node _ _ r, true => r

def nodes : Trie V → ℕ
  | .empty => 0
  | .node _ l r => l.nodes + r.nodes + 1

@[simp] theorem nodes_empty : (empty : Trie V).nodes = 0 := rfl

def get (t : Trie V) : Bits → Option V
  | [] => t.here
  | b :: k => (t.child b).get k

def put (t : Trie V) : Bits → V → Trie V
  | [], v => .node (some v) (t.child false) (t.child true)
  | false :: k, v => .node t.here ((t.child false).put k v) (t.child true)
  | true :: k, v => .node t.here (t.child false) ((t.child true).put k v)

@[simp] theorem get_empty (k : Bits) : (empty : Trie V).get k = none := by
  induction k with
  | nil => rfl
  | cons b k ih => exact ih

@[simp] theorem get_put (t : Trie V) (k : Bits) (v : V) (j : Bits) :
    (t.put k v).get j = if j = k then some v else t.get j := by
  induction k generalizing t j with
  | nil =>
    cases j with
    | nil => simp [put,get,here]
    | cons b j => cases b <;> simp [put,get,child]
  | cons b k ih =>
    cases j with
    | nil => cases b <;> simp [put,get,here]
    | cons c j => cases b <;> cases c <;> simp [get,put,child,ih]

theorem nodes_put (t : Trie V) (k : Bits) (v : V) :
    (t.put k v).nodes ≤ t.nodes + (k.length+1) := by
  induction k generalizing t with
  | nil => cases t <;> simp [put,nodes,child]
  | cons b k ih =>
    have h := ih (t.child b)
    cases b <;> cases t <;>
      simp only [put,child,nodes,List.length_cons] at h ⊢ <;> omega

/-- Each descent reads one node, including the case of a missing pointer.
A missing branch consumes the rest of the key at the same rate. -/
def fetch (t : Trie V) : Bits → Option V × ℕ
  | [] => (t.here,1)
  | b :: k => let z := (t.child b).fetch k; (z.1,z.2+1)

/-- Read the old node on descent, allocate a fresh node on return.
The last step replaces the value while retaining both children. -/
def insert (t : Trie V) : Bits → V → Trie V × ℕ
  | [], v => (.node (some v) (t.child false) (t.child true),1)
  | false :: k, v =>
    let z := (t.child false).insert k v
    (.node t.here z.1 (t.child true),1+z.2+1)
  | true :: k, v =>
    let z := (t.child true).insert k v
    (.node t.here (t.child false) z.1,1+z.2+1)

theorem fetch_eq (t : Trie V) (k : Bits) : t.fetch k = (t.get k,k.length+1) := by
  induction k generalizing t with
  | nil => rfl
  | cons b k ih => simp only [fetch,get,ih,List.length_cons]

theorem insert_eq (t : Trie V) (k : Bits) (v : V) :
    t.insert k v = (t.put k v,2*k.length+1) := by
  induction k generalizing t with
  | nil => rfl
  | cons b k ih =>
    cases b <;> simp only [insert,put,ih,List.length_cons,Prod.mk.injEq,true_and] <;> omega

end Trie
end Frodo.Security.Figure5Matching.Resources.Indexed
