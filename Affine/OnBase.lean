module
public import Affine.BranchEquality
public import Affine.Matched

@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

namespace Chart
open OAI.NumberTheory.Transcendence.Analytic
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀)
variable (ℓ : K → T)
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (samp : ∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b))
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))

abbrev Tail := (comap (Sigma.fst : (Σ i, Point S v i) → ℕ) atTop)

def readAt (g : Reader K) (p : Σ i, Point S v i) (a : K) : ℂ :=
  g a (coords S v ℓ p.1 p.2)

omit [DecidableEq ι] in
include hv slot samp adv ht in
theorem relation {a : K} {f g : (K → ℂ) → ℂ}
    (hf : Regular (Set.range y ∪ Set.range z) a f)
    (hg : Regular (Set.range y ∪ Set.range z) a g) :
    ∀ᶠ p in Tail S v, f (coords S v ℓ p.1 p.2) = g (coords S v ℓ p.1 p.2) := by
  have center : ∀ᶠ i in atTop, f (C.day i).sample = g (C.day i).sample := by
    by_contra bad
    have freq : ∃ᶠ i in atTop, f (C.day i).sample ≠ g (C.day i).sample :=
      fun e => bad (e.mono fun _ he => not_not.mp he)
    choose w le fail using frequently_atTop.mp freq
    obtain ⟨P,_,_,data⟩ := (reindex C w le).realize adv ht
    let F := P.M.subtype.comp P.lift
    let u := fun i => (C.day (w i)).sample
    have inp (b : K) (h : b ∈ Set.range y ∪ Set.range z) :
        F b = seqGerm (hyperfilter ℕ) (fun i => u i b) :=
      (P.lift_eq b).trans (Germ.coe_eq.mpr (.of_forall fun i => (data i).2.2.2 b h))
    obtain ⟨i,hi⟩ := (Germ.coe_eq.mp ((hf.formula F u inp).symm.trans (hg.formula F u inp))).exists
    exact fail i hi
  have fixed := vanishing S v hv ((rational S v hv).sub_mem
    (entry S v hv ℓ slot hf) (entry S v hv ℓ slot hg))
  apply eventually_comap.mpr
  filter_upwards [center,fixed] with i eq same p hp
  subst i
  have ec : coords S v ℓ p.1 (atCenter S v p.1) = (C.day p.1).sample :=
    funext fun b => (samp p.1 b).symm
  apply sub_eq_zero.mp
  apply (same (atCenter S v p.1) p.2).mp
  change f (coords S v ℓ p.1 (atCenter S v p.1)) - g (coords S v ℓ p.1 (atCenter S v p.1)) = 0
  rw [ec,eq,sub_self]

omit [Fintype ι] [DecidableEq ι] in
include hv slot in
theorem read_limit {g : Reader K} (hg : Reads y z g) (a : K) :
    Tendsto (fun p => readAt S v ℓ g p a) (Tail S v) (𝓝 (a:ℂ)) :=
  ((hg a).near (coords S v ℓ) (fun b h => approaches S v hv ℓ (slot b h))).1

def parameters {B : Type} (g : Reader K) (b : B → K) (p : Σ i, Point S v i) :=
  readAt S v ℓ g p ∘ b

omit [Fintype ι] [DecidableEq ι] in
include hv slot in
theorem parameter_limit {B : Type} (g : Reader K) (hg : Reads y z g) (b : B → K) :
    Tendsto (parameters S v ℓ g b) (Tail S v) (𝓝 (K.val ∘ b)) :=
  tendsto_pi_nhds.mpr fun i => read_limit S v hv ℓ slot hg (b i)

omit [DecidableEq ι] in
include hv slot samp adv ht in
/-- Every fixed rational expression on a late chart is the value of
the full-base analytic branch at its transcendence coordinates. -/
theorem on_base {B : Type} [Fintype B] (g : Reader K) (hg : Reads y z g)
    {b : B → K} (hb : IsTranscendenceBasis ℚ b)
    (G : K →+* HolOs (K.val ∘ b)) (val : ∀ a, HolRing.value (G a) = (a:ℂ))
    (base : ∀ j, G (b j) = HolOs.coord (K.val ∘ b) j) (a : K) :
    ∀ᶠ p in Tail S v, readAt S v ℓ g p a =
        Base.ev G (parameters S v ℓ g b p) a := by
  apply mem_iff_ultrafilter.mpr
  intro U hU
  let r (u : K) := seqGerm U (fun p => readAt S v ℓ g p u)
  have same {x : K} {f} (hf : Regular (Set.range y ∪ Set.range z) x f) :
      r x = seqGerm U (fun p => f (coords S v ℓ p.1 p.2)) :=
    Germ.coe_eq.mpr ((relation S v hv C ℓ slot samp adv ht (hg x) hf).filter_mono hU)
  let R : K →+* UltraGerm U ℂ := {
    toFun := r
    map_zero' := by have e := same (Regular.rat 0); simp only [Rat.cast_zero] at e; exact e
    map_one' := by have e := same (Regular.rat 1); simp only [Rat.cast_one] at e; exact e
    map_add' := fun x y => same (.add (hg x) (hg y))
    map_mul' := fun x y => same (.mul (hg x) (hg y)) }
  have lim := (parameter_limit S v hv ℓ slot g hg b).mono_left hU
  let D := (Base.along lim).comp G
  have e : R = D := by
    apply Base.unique_branch hb K.val.toRingHom
    · exact fun x => ⟨_,rfl,(read_limit S v hv ℓ slot hg x).mono_left hU⟩
    · intro x
      have cont := (G x).holAt_rep.analyticAt.continuousAt.tendsto.comp lim
      rw [HolOs.rep_self,val] at cont
      exact ⟨_,rfl,cont⟩
    · intro k
      rw [show D (b k) = Base.along lim (G (b k)) from rfl,base]
      have eq : (HolOs.coord (K.val ∘ b) k).rep =ᶠ[𝓝 (K.val ∘ b)] fun p => p k :=
        rep_holGerm (regAt_apply _)
      exact Germ.coe_eq.mpr ((eq.comp_tendsto lim).symm)
  exact Germ.coe_eq.mp (DFunLike.congr_fun e a)

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.Tail
#print axioms Schanuel.Sheet.Chart.readAt
#print axioms Schanuel.Sheet.Chart.relation
#print axioms Schanuel.Sheet.Chart.read_limit
#print axioms Schanuel.Sheet.Chart.parameters
#print axioms Schanuel.Sheet.Chart.parameter_limit
#print axioms Schanuel.Sheet.Chart.on_base
