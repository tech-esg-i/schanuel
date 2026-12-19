/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Integer relations among path tests

Following §M3 of the Schanuel manuscript, describe the tests by a split integer matrix.
Each additional test can require an integer combination of the variables to vanish.
Finitely many such tests enforce all integer relations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries Matrix

variable {K : IntermediateField ℚ ℂ} {I α : Type}

namespace Face
variable {l m : ℕ}

/-- View a short test as a face of the one common cube. -/
def slot (h : l ≤ m) := Fin.castLEEmb (Nat.succ_le_succ h)

def pad {A : Type} (_h : l ≤ m) (a : A) (v : Fin (l+1) → A) (i : Fin (m+1)) : A :=
  if hi : i.val < l+1 then v ⟨i.val,hi⟩ else a

@[simp] theorem read {A : Type} (h : l ≤ m) (a : A) (v : Fin (l+1) → A) (i) :
    pad h a v (slot h i) = v i := by
  unfold pad
  exact dite_eq_left (show (slot h i).val < l+1 from i.isLt)

lemma outside {A : Type} (h : l ≤ m) (a : A) (v : Fin (l+1) → A)
    (i) (hi : i ∉ Set.range (slot h)) : pad h a v i = a := by
  exact dite_eq_right (fun hl => hi ⟨⟨i.val,hl⟩,rfl⟩)

def vert (h : l ≤ m) := pad h false

@[simp] lemma origin (h : l ≤ m) : vert h (fun _ => false) = fun _ => false := by
  ext i
  simp [vert,pad]

def extendTest (h : l ≤ m) (t : PathTest K I α l) : PathTest K I α m :=
  ⟨t.v, pad h 0 t.b, t.eye⟩

def restrictTest (h : l ≤ m) (t : PathTest K I α m) : PathTest K I α l :=
  ⟨t.v, t.b ∘ slot h, t.eye⟩

@[simp] lemma restrict_extend (h : l ≤ m) (t : PathTest K I α l) :
    restrictTest h (extendTest h t) = t := by
  simp [restrictTest,extendTest,Function.comp_def]

lemma input (h : l ≤ m) (t : PathTest K I α l) (u) :
    (extendTest h t).input (vert h u) = t.input u := by
  unfold PathTest.input cubeInput
  congr 1
  symm
  apply Fintype.prod_of_injective (slot h) (slot h).injective
  · intro i hi
    simp [vert,outside h false u i hi]
  · intro i
    simp [extendTest,vert]

end Face

open Face
variable [Fintype I]

structure IntegralDiagram (m : ℕ) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (e : I → K⟦X⟧) (target : ℕ → (I → ℂ) → Prop) where
  Var : Type
  Slot : Type
  [ftVar : Fintype Var]
  [ftSlot : Fintype Slot]
  [decVar : DecidableEq Var]
  [decSlot : DecidableEq Slot]
  mark : Var
  M : Matrix (Slot × (Fin (m+1) → Bool)) Var ℤ
  split : ∀ j, ∃ t, ∀ k, M t k = if k = j then 1 else 0
  screen : Slot → PathTest K I α m
  good : ∀ s, (screen s).good H deg
  high : ∃ v : Var → I → K⟦X⟧, v mark = e ∧ ∀ s u, ∑ j, M (s,u) j • v j = (screen s).input u
  low : ∀ l (h : l ≤ m) (w : Var → I → ℂ⟦X⟧),
    (∀ s, (restrictTest h (screen s)).accept H deg (fun u => ∑ j, M (s,vert h u) j • w j)) →
    target l (constant (w mark))

attribute [instance] IntegralDiagram.ftVar IntegralDiagram.ftSlot IntegralDiagram.decVar IntegralDiagram.decSlot

variable {m : ℕ} {H : α → Matrix I I K⟦X⟧} {deg : I → ℕ} {e : I → K⟦X⟧}
    {target : ℕ → (I → ℂ) → Prop}

namespace IntegralDiagram

variable (D : IntegralDiagram m H deg e target)

instance : Nonempty D.Var := ⟨D.mark⟩

instance : Nonempty D.Slot :=
  (D.split D.mark).elim fun t _ => ⟨t.1⟩

lemma split_matrix : ∃ L : Matrix _ _ ℤ, L * D.M = (1 : Matrix D.Var D.Var ℤ) := by
  choose t ht using D.split
  refine ⟨of fun i j => if j = t i then 1 else 0, ?_⟩
  ext i k
  simp [mul_apply, ht, Matrix.one_apply,eq_comm]

lemma high_lift : ∃ v : D.Var → I → ℂ⟦X⟧, v D.mark = Osculation.lift ∘ e ∧
    ∀ s u, ∑ j, D.M (s,u) j • v j = Osculation.lift ∘ (D.screen s).input u := by
  obtain ⟨v,start,h⟩ := D.high
  refine ⟨fun j => Osculation.lift ∘ v j, by simp only [start], fun s u => ?_⟩
  rw [← h]
  funext i
  simp

end IntegralDiagram

private lemma match_rows {J A B : Type} [Fintype J]
    [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    (v : J → A) (w : J → B)
    (compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker) :
    ∃ T : A →ₗ[ℚ] B, ∀ j, T (v j) = w j := by
  classical
  have : Module.Injective ℤ B := by
    let : DivisibleBy B ℤ := ⟨fun b n => (n:ℚ)⁻¹ • b, by simp, fun {n} b h => by
      simpa only [Int.cast_smul_eq_zsmul] using
        smul_inv_smul₀ ((Int.cast_ne_zero (α := ℚ)).mpr h) b⟩
    exact (Module.Baer.of_divisible _).injective
  let f := Fintype.linearCombination ℤ v
  obtain ⟨L,hL⟩ := Module.Injective.out
    (f.range.subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    (f.ker.liftQ (Fintype.linearCombination ℤ w) compat)
  refine ⟨⟨L.toAddHom, map_rat_smul L⟩, fun j => ?_⟩
  let z (k : J) : ℤ := if k = j then 1 else 0
  have h : L (Fintype.linearCombination ℤ v z) = Fintype.linearCombination ℤ w z :=
    hL (f.ker.mkQ z)
  change L (v j) = _
  simpa [Fintype.linearCombination_apply,z,ite_smul] using h

private theorem exists_integralDiagram {S : Type} [Fintype S]
    (screen : S → PathTest K I α m)
    (good : ∀ s, (screen s).good H deg)
    (s₀ : S) (init : (screen s₀).v = e)
    (force : ∀ l (h : l ≤ m) (T : Operator K I),
      (∀ s, (restrictTest h (screen s)).accept H deg (fun u => T ((screen s).input (vert h u)))) →
      target l (constant (T e))) :
    Nonempty (IntegralDiagram m H deg e target) := by
  classical
  let J := S × (Fin (m+1) → Bool)
  let v (j : J) := (screen j.1).input j.2
  have base : v (s₀, fun _ => false) = e := (PathTest.input_false _).trans init
  obtain ⟨R,rel⟩ := IsNoetherian.noetherian (Fintype.linearCombination ℤ v).ker
  refine ⟨{
    Var := J
    Slot := S ⊕ R
    mark := (s₀,fun _ => false)
    M := of fun t k => Sum.elim
      (fun s => if k = (s,t.2) then 1 else 0)
      (fun r : R => if t.2 = (fun _ => false) then r.val k else 0)
      t.1
    split := fun (s,u) => ⟨(.inl s,u), fun _ => rfl⟩
    screen := Sum.elim screen (fun _ => ⟨0,fun _ => 1,none⟩)
    good := Sum.rec good (fun _ _ => by simp)
    high := ⟨v,base,?_⟩
    low := ?_ }⟩
  · rintro (s|r) u
    · simp [ite_smul,v,J]
    have h : ∑ j, r.val j • v j = 0 :=
      show r.val ∈ (Fintype.linearCombination ℤ v).ker from rel ▸ Submodule.subset_span r.property
    by_cases hu : u = (fun _ => false)
    · simpa [hu, PathTest.input,cubeInput] using h
    · simp [hu,PathTest.input,cubeInput]
  · intro l hl w accept
    have compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker := by
      rw [← rel, Submodule.span_le]
      intro r hr
      show ∑ j, r j • w j = 0
      have h := accept (.inr ⟨r,hr⟩)
      simp only [Sum.elim_inr,restrictTest,PathTest.accept,of_apply] at h
      rw [Finset.sum_eq_single (fun _ => false)] at h
      · have one : logSlope (1:K) = 1 := Ring.mul_inverse_cancel _ logFactor_one_unit
        simpa [cubeRow,one] using h
      · intro u _ ne
        have n : vert hl u ≠ (fun _ => false) := by
          intro a
          exact ne (funext fun i => (read hl false u i).symm.trans (congrFun a (slot hl i)))
        simp [n]
      · simp
    obtain ⟨T,hT⟩ := match_rows v w compat
    rw [← hT,base]
    apply force l hl
    intro s
    have eq (u) : T ((screen s).input (vert hl u)) = w (s,vert hl u) := hT (s,vert hl u)
    simpa [ite_smul,J,eq] using accept (.inl s)

/-- Unite every lower order's finite family of tests, before selecting paths. -/
theorem FiniteTests.exists_diagram
    (h : ∀ l, l ≤ m → FiniteTests l H deg e (target l)) :
    Nonempty (IntegralDiagram m H deg e target) := by
  classical
  choose F good force using fun i : Fin (m+1) => h i.val (Nat.le_of_lt_succ i.isLt)
  let S := Σ i : Fin (m+1), ↥(F i)
  let screen : Option S → PathTest K I α m
    | some ⟨i,s⟩ => extendTest (Nat.le_of_lt_succ i.isLt) s.val
    | none => ⟨e,0,none⟩
  refine exists_integralDiagram screen ?_ none rfl ?_
  · rintro (_|⟨i,s⟩)
    · simp [PathTest.good,screen]
    · intro a ha
      obtain ⟨b,v⟩ := good i s.val s.property a ha
      refine ⟨?_,v⟩
      funext j
      simp [screen,extendTest,b,pad]
  intro l hl T pass
  let i : Fin (m+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  apply force i T
  intro s hs
  simpa only [screen,restrict_extend,input,PathTest.pass,Function.comp_def] using
    pass (some ⟨i,⟨s,hs⟩⟩)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
