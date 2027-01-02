import BitRows
import BitEncoding

/-! A digest loader whose request order is the order of users in the
public input. It writes separate slices even if some public keys coincide.
The generated instruction skeleton never branches on key equality. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p)
open Assembler Fetch
variable (w : ℕ)

def headWord (p : Profile) (u w : ℕ) := Fin.natAdd (slots p u) (0 : Fin (w+1))
def startX (p : Profile) (u w : ℕ) :=
  instruction (p:=p) (w:=slots p u+w) (.localGate (.x (headWord p u w)))
def moveTo (p : Profile) (u w : ℕ) := move (p:=p) (w:=slots p u+w) (headWord p u w) 0 0
def front (p : Profile) (u w : ℕ) := startX p u w ++ moveTo p u w
def taps (p : Profile) (w : ℕ) (i : Fin u) : List (Op p (slots p u+w+1)) :=
  (slice p i).reverse.flatMap fun j =>
    capture (Fin.castAdd (w+1) j) (.inr ((finProdFinEquiv (m:=u) (n:=width p)).symm j).2)
def middle (p : Profile) (w : ℕ) (i : Fin u) :=
  let hash := instruction (p:=p) (w:=slots p u+w) .privateHash
  [literal .reset] ++ startX p u w ++ hash ++ ins (taps p w i) ++ hash ++ front p u w
def back (p : Profile) (u w : ℕ) := [literal .reset] ++ startX p u w
def stop (p : Profile) (u w : ℕ) :=
  [literal .reset,literal .tail] ++ move (p:=p) (w:=slots p u+w) 0 0 0

def body (i : Fin u) := front p u w ++ [Demand.keyToken (keys i)] ++ middle p w i ++
    [Demand.keyToken (keys i)] ++ back p u w

theorem body_eq (i : Fin u) : ins (w:=slots p u+w) (chunk keys w i) = body keys w i := by
  have g : samples (pick keys) w (slice p i) = taps p w i := rfl
  simp only [body,chunk,batchAt,g,ask,ins,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    instruction,Assembler.issue,query,row,middle,front,back,startX,moveTo,headWord,
    List.append_nil,List.cons_append,List.nil_append,List.append_assoc]
  rfl

theorem skeleton : tape keys w = [literal .boot] ++
    (List.finRange u).flatMap (body keys w) ++ stop p u w := by
  have cat (xs : List (Fin u)) :
      ins (w:=slots p u+w) (xs.flatMap (chunk keys w)) = xs.flatMap (body keys w) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,ins,List.flatMap_append,← ins,← ins,body_eq,ih,List.flatMap_cons]
  simp only [tape,StructPort.stream,List.flatMap_nil,Assembler.emit,code,cat,segments,show (ins (p:=p) (w:=slots p u+w) []) = [] by rfl,List.flatMap_nil,List.nil_append,
    List.append_nil,List.append_assoc,stop]

open Demand.Binary (key left right token_wires)

def firstBits (p : Profile) := Demand.Binary.encode [literal (p:=p) .boot]
def startBits (p : Profile) (u w : ℕ) := Demand.Binary.encode (front p u w) ++ left p
def innerBits (p : Profile) (w : ℕ) (i : Fin u) := right p ++ Demand.Binary.encode (middle p w i) ++ left p
def endBits (p : Profile) (u w : ℕ) := right p ++ Demand.Binary.encode (back p u w)
def lastBits (p : Profile) (u w : ℕ) := Demand.Binary.encode (stop p u w)

def sectionBits (i : Fin u) := startBits p u w ++ key (keys i) ++ innerBits p w i ++
    key (keys i) ++ endBits p u w

theorem section_eq (i : Fin u) : Demand.Binary.encode (body keys w i) = sectionBits keys w i := by
  simp only [sectionBits,body,startBits,innerBits,endBits,Demand.Binary.encode,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,token_wires,List.append_assoc]

theorem binary : Demand.Binary.encode (tape keys w) =
    firstBits p ++ (List.finRange u).flatMap (sectionBits keys w) ++ lastBits p u w := by
  have cat (xs : List (Fin u)) :
      Demand.Binary.encode (xs.flatMap (body keys w)) = xs.flatMap (sectionBits keys w) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,Demand.Binary.encode,List.flatMap_append,← Demand.Binary.encode,← Demand.Binary.encode,section_eq,ih,List.flatMap_cons]
  rw [skeleton,Demand.Binary.encode,List.flatMap_append,List.flatMap_append,← Demand.Binary.encode,← Demand.Binary.encode,cat]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
