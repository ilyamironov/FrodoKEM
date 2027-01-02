import MonitorPrintPlace
import MonitorPrintLoader
import PublicDecisionProgram
import AddressPrintBridge
import AddressBus

/-! Offset the loader and private-query bridge by the base of the
detector on the common work tape. Both use physical wire counters. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open AddressWire (Instr)
open AddressWire.Binary (encode)
open BitSparse.Project (onBank shift)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {d n w m a b : ℕ}

theorem twice (f : Fin m ↪ Fin (a+1)) (g : Fin n ↪ Fin m)
    (j : Fin n ↪ Fin (b+1)) (e : ∀ i, (f (g i)).val = (j i).val) (xs : List (Op p n)) :
    legacy (Placement.lift f (Placement.lift g xs)) = legacy (Placement.lift j xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : Assembler.instruction (Placement.op f (Placement.op g x)) =
        Assembler.instruction (Placement.op j x) := by
      cases x with
      | localGate t =>
        cases t <;> simp only [Placement.op,Placement.wire,Assembler.instruction,Assembler.issue,
          Assembler.move,Fin.val_zero,e]
      | drive s =>
        cases s <;> simp only [Placement.op,Assembler.instruction,Assembler.issue,
          Assembler.move,Fin.val_zero,e]
      | tap =>
        simp only [Placement.op,Assembler.instruction,Assembler.issue,Assembler.move,Fin.val_zero,e]
      | shared | privateHash => rfl
    simp only [Placement.lift,List.map_cons,legacy_cons,step] at ih ⊢
    rw [ih]

theorem bank_at (f : Fin (a+w+1) ↪ Fin (m+1)) (e : ∀ i, (f i).val = b + i.val)
    (xs : List (Op p (w+1))) :
    encode (AddressWire.Install.code f ((onBank a xs).map Instr.legacy)) = legacy (onBank (b+a) xs) := by
  rw [code_legacy]
  exact twice f (shift a w) (shift (b+a) w) (by
    intro i
    rw [e]
    exact (Nat.add_assoc b a i.val).symm) xs

section
open AddressWire
open Figure5LimitedEncoding (bits)
open StructPort

theorem exchange_at {D : Type} {e : Header p ≃ D × UniformGate.Bits n} (router : Router e)
    (f : Fin w ↪ Fin m) (dst : Fin n ↪ Fin w) :
    AddressWire.Install.code f (Bridge.exchange router dst) = Bridge.exchange router (dst.trans f) := by
  unfold Bridge.exchange Bridge.sweep
  generalize List.finRange n = js
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.flatMap_cons,Install.append,ih,List.flatMap_cons]; rfl

theorem lookup_at (f : Fin w ↪ Fin m) (src : Fin (bits p) → Fin w)
    (dst : Fin (p.secBytes*8) ↪ Fin w) :
    AddressWire.Install.code f (Bridge.lookupH (p:=p) src dst) =
      Bridge.lookupH (p:=p) (f ∘ src) (dst.trans f) := by
  have route : AddressWire.Install.code f (routeH (p:=p) src) = routeH (p:=p) (f ∘ src) := by
    rw [AddressWire.Install.code,routeH,routeH,transfers,transfers,List.map_map]
    rfl
  simp only [Bridge.lookupH,invokeH,Install.append,exchange_at,route]
  rfl

end

variable (x : Input) {V O : ℕ → ℕ}
    (f : ∀ i, Fin (Loader.width x i+1) ↪ Fin (V i+1))
    (eq : ∀ i j, (f i j).val = O i + j.val)
    (offset : Counter (PacketBits x.p x.u x.c) d (fun i _ _ => O i))
local notation "In" => PacketBits x.p x.u x.c

def loadAt : Script In d (fun i z _ =>
    encode (AddressWire.Install.code (f i) ((Loader.ops x i z).map Instr.legacy))) :=
  let base := offset.weaken.weaken.add (Address.number x (d+2) Address.first)
  (Script.forSize x.users (Digest.printRow x base)).congr (by
    intro i z r _
    rw [Script.iterations_ofFn _ _ _ _ (Digest.rowBits z (O i + Address.first.eval x i)) (by
          intros; rfl),
      Loader.ops,WideRead.Board.loader,bank_at (f i) (eq i),Digest.bank_eq,Address.first_eq,
      List.flatMap_def,List.finRange,List.map_ofFn]
    simp only [Nat.zero_add]
    rfl)

variable [∀ i, NeZero (x.u i)]
local notation "bus" i:max z:max => WideRead.bus (Address.layout x i z)

def bridgeAt : Script In d (fun i z _ =>
    encode (AddressWire.Install.code (f i) (AddressWire.Bridge.Raw.code (bus i z)))) :=
  let addr := offset.add (Address.number x d Address.outputBase)
  let reply := offset.add (Address.number x d Decision.replyBase)
  (AddressWire.Print.lookupH (p:=x.p) (input:=In) (W:=V) (d:=d)
    (fun i z _ => f i ∘ (bus i z).addr)
    (fun j => (addr.add (Counter.const j.val)).congr (by
      intro i z r _
      rw [Function.comp_apply,eq,Nat.add_assoc]
      exact congrArg (O i + ·) (Address.address_eq x i z j).symm))
    (fun i z _ => (bus i z).reply.trans (f i))
    (fun j => (reply.add (Counter.const j.val)).congr (by
      intro i z r _
      change O i + Decision.replyBase.eval x i + j.val = (f i ((bus i z).reply j)).val
      rw [eq,Nat.add_assoc]
      exact congrArg (O i + ·) (Decision.reply_eq x i z j).symm))).congr
    (fun i z _ _ => congrArg encode (lookup_at (p:=x.p) (f i) (bus i z).addr (bus i z).reply).symm)

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
