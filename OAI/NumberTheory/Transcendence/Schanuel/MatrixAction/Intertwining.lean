module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.FourthMoment
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Trace

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Intertwining products of matrix actions

Pushing gates through the wiring identifications of classically- and
quantum-labelled registers gives the coherence identities for their
displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Pattern

open Presentation Circuit Alphabet ComplexGL

variable {ι : Type} {w : ThermalScale ι}

def Intertwines {X Y : ThermalReg w} (t : X ⇝ Y) (a : X ⇝ X) (b : Y ⇝ Y) : Prop :=
  t ⨟ b = a ⨟ t

namespace Intertwines

variable {X Y : ThermalReg w} {t : X ⇝ Y} {a : X ⇝ X} {b : Y ⇝ Y}

lemma of_perm {e : ∀ i, X i ≃ Y i} (ht : t = MatrixIso.perm e)
    (h : ∀ i p q, b.mat i (e i p) (e i q) = a.mat i p q) :
    Intertwines t a b := by
  subst t
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, Equiv.mul_pmat, Equiv.pmat_mul]
  ext p q
  simpa using (h i ((e i).symm p) q)

variable {E : ThermalSystem w}

lemma act (h : Intertwines t a b) (x : E X) :
    run b (run t x) = run t (run a x) := by
  rw [← run_seq, h, run_seq]

lemma bill (h : Intertwines t a b) {x : E X} {y : E Y} (hy : y = run t x) :
    dist (run b y) y = dist (run a x) x := by
  rw [hy, h.act, dist_run]

end Intertwines

variable (P : Pattern w) (te : w.temp = w.eps) (E : ThermalSystem w)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

lemma gate_embed (f : X ≃ Y) (g : Y → ComplexGL Q) :
    Intertwines (P.embed f ⨷ idG) (P.gateIso te (g ∘ f)) (P.gateIso te g) := by
  apply Intertwines.of_perm
  · simp only [embed, MatrixIso.perm_idG, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_comp]

lemma gate_wire (f : Q ≃ R) (g : X → ComplexGL Q) :
    Intertwines (idG ⨷ P.embed f) (P.gateIso te g)
      (P.gateIso te (fun x => wire f (g x))) := by
  apply Intertwines.of_perm
  · simp only [embed, MatrixIso.perm_idG, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_wire]

lemma gate_outer (X : Type) [Alphabet X] (g : Y → ComplexGL Q) :
    Intertwines (invG assocG ⨟ P.zip X Y ⨷ idG)
      (idG ⨷ P.gateIso te g) (P.gateIso te (fun z => g z.2)) := by
  apply Intertwines.of_perm
  · simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_assocG, MatrixIso.perm_invG,
      MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [bleach_spectator', Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_inner (Y : Type) [Alphabet Y] (g : X → ComplexGL Q) :
    Intertwines (assocG ⨟ idG ⨷ swapG ⨟ invG assocG ⨟ P.zip X Y ⨷ idG)
      (P.gateIso te g ⨷ idG) (P.gateIso te (fun z => g z.1)) := by
  apply Intertwines.of_perm
  · simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [bleach_spectator, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_duo (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    Intertwines
      (assocG ⨟ idG ⨷ (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) ⨟
        invG assocG ⨟ P.zip X Y ⨷ P.zip Q R)
      (P.gateIso te g ⨷ P.gateIso te h)
      (P.gateIso te (fun z => (g z.1).kronecker (h z.2))) := by
  apply Intertwines.of_perm
  · simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [bleach_kron, Matrix.kroneckerMap_apply, bleach_spectator, bleach_spectator',
    Finset.prod_mul_distrib, ite_and]
  split_ifs <;> rfl

omit [Fintype Q] in
lemma prod_ident (i : ι) (p q : P.block Q i) :
    ∏ j, (1 : Matrix Q Q ℂ) (p j) (q j) = (1 : Matrix (P.block Q i) _ ℂ) p q := by
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h he he <;> try rfl
  · exact (he (funext fun j => h j (Finset.mem_univ _))).elim
  · exact (h (fun _ _ => congrFun he _)).elim

lemma gate_post (R : Type) [Alphabet R] [Fintype R] [DecidableEq R] (g : X → ComplexGL Q) :
    Intertwines (assocG ⨟ idG ⨷ P.zip Q R)
      (P.gateIso te g ⨷ idG) (P.gateIso te (fun x => (g x).kronecker 1)) := by
  apply Intertwines.of_perm
  · simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_assocG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  simp [bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL R)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma gate_pre (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q] (g : X → ComplexGL R) :
    Intertwines (assocG ⨟ idG ⨷ (swapG ⨟ P.zip Q R))
      (P.gateIso te g ⨷ idG)
      (P.gateIso te (fun x => (1 : ComplexGL Q).kronecker (g x))) := by
  apply Intertwines.of_perm
  · simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  rw [mul_comm]
  simp [bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL Q)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma exists_replug {A B : ThermalReg w} (a : A ⇝ A) (e : ∀ i, B i ≃ A i) :
    ∃ b : B ⇝ B, ∀ i p q, b.mat i p q = a.mat i (e i p) (e i q) := by
  use MatrixIso.perm e ⨟ a ⨟ MatrixIso.perm (fun i => (e i).symm)
  intro i p q
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, MatrixIso.mat_perm,
    Equiv.pmat_mul, Equiv.mul_pmat]
  simp

def unbox (Q : Type) [Alphabet Q] (i : ι) :
    P.block Q i ≃ P.screenReg Unit Q i where
  toFun q := ((fun _ => ()), q)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl

def ReelIso (g : ComplexGL Q) (d : P.block Q ⇝ P.block Q) : Prop :=
  ∀ i p q, d.mat i p q = ∏ j, g.val (p j) (q j)

include te in
lemma reelIso_exists (g : ComplexGL Q) (h : g.val.det = 1) : ∃ d, P.ReelIso g d := by
  obtain ⟨d,hd⟩ := exists_replug (P.gateIso te (fun _ : Unit => g)) (P.unbox Q)
  use d
  intro i p q
  rw [hd, gateIso_mat, gateMatrix_apply, ite_eq_left (by rfl)]
  exact Finset.prod_congr rfl fun j _ => by
    rw [bleach_single _ (fun _ => h)]
    rfl

lemma gate_byKey (f : X → Equiv.Perm Q) :
    Intertwines (P.zip X Q) (P.gateIso te (fun x => perm (f x)))
      (P.embed (byKey f)) := by
  apply Intertwines.of_perm
  · simp only [zip]
    rfl
  intro i p q
  rw [embed, MatrixIso.mat_perm, Equiv.pmat_apply', gateIso_mat, gateMatrix_apply]
  have e : P.zipEquiv X Q i p = P.embedEquiv (byKey f) i (P.zipEquiv X Q i q) ↔
      p.1 = q.1 ∧ ∀ j, p.2 j = f (p.1 j) (q.2 j) := by
    constructor
    · intro h
      have h' : ∀ j, (p.1 j, p.2 j) = (q.1 j, f (q.1 j) (q.2 j)) := congrFun h
      simp only [Prod.mk.injEq] at h'
      exact ⟨funext (fun j => (h' j).1), fun j => (by rw [(h' j).1]; exact (h' j).2)⟩
    · rintro ⟨h₁,h₂⟩
      apply P.block_ext
      intro j
      simp [h₂ j,h₁]
  simp only [bleach_uni (fun x => perm (f x)) (fun x => Uni.perm _),
    perm_apply]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h h₁ h₂ h₁ h₂ <;> try rfl
  · exact (h₂ (fun j _ => (e.mp h).2 j)).elim
  · exact (h₁ (e.mp h).1).elim
  · exact (h (e.mpr ⟨h₁, fun j => h₂ j (Finset.mem_univ _)⟩)).elim

lemma gate_stereo (X : Type) [Alphabet X] (g : ComplexGL (Q × R)) (h : g.val.det = 1) :
    ∃ d : P.block Q ◇ P.block R ⇝ P.block Q ◇ P.block R,
      (∀ i p q, d.mat i p q = ∏ j, g.val (p.1 j, p.2 j) (q.1 j, q.2 j)) ∧
      Intertwines (idG ⨷ P.zip Q R) (idG ⨷ d)
        (P.gateIso te (fun _ : X => g)) := by
  obtain ⟨a,ha⟩ := P.reelIso_exists te g h
  obtain ⟨d,hd⟩ := exists_replug (B := P.block Q ◇ P.block R) a (P.zipEquiv Q R)
  refine ⟨d, fun i p q => (hd i p q).trans (ha ..), ?_⟩
  apply Intertwines.of_perm
  · simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, hd, ha]
  simp [bleach_single (fun _ : X => g) (fun _ => h), Matrix.one_apply]

end Pattern

/-! ## ThermalSystem scale statements, before the ancient limit -/

/-- Packaged inputs. -/
structure MatrixAction.Construction where
  ι : Type
  w : Presentation.ThermalScale ι
  E : ThermalSystem w
  P : Pattern w
  C : ℝ
  B : Broadcast
  A : StateSpace
  te : w.temp = w.eps
  flame : E.TwoTempBound C
  ctrl : E.UnitCtrl
  dial : Presentation.MatrixIso.DiagonalLaw E
  gauge : Disk.Gauge E
  tr : Transmission E P B A

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

abbrev Rack (X Q : Type) [Alphabet X] [Alphabet Q] :=
  D.E (D.P.block X ◇ D.P.block Q)

def gate (g : X → ComplexGL Q) := D.P.gateIso D.te g

def amp := √(Real.log D.P.k)
lemma amp_pos : 0 < D.amp := Real.sqrt_pos_of_pos D.P.log_pos
lemma amp_sq : D.amp ^ 2 = Real.log D.P.k := Real.sq_sqrt D.P.log_pos.le

def imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) : D.Rack X Q :=
  x ⊠ D.P.ghz D.E Q t t

def invoice (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) : ℝ :=
  dist (run (D.gate g) (D.imageOf Q x t)) (D.imageOf Q x t) * D.amp

lemma invoice_embed (f : X ≃ Y) (x : D.E (D.P.block X)) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (D.P.embed f) x) t g = D.invoice x t (g ∘ f) := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_embed D.te f g).bill (by rw [imageOf, imageOf, run_par, run_id])

lemma invoice_wire (f : Q ≃ R) (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) :
    D.invoice x t (fun p => wire f (g p)) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_wire D.te f g).bill (by
    rw [imageOf, imageOf, run_par, run_id, D.P.run_embed_ghz _ _ le_rfl])

lemma invoice_spectator (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) :
    D.invoice (run (D.P.zip X Y) (x ⊠ y)) t (fun p => g p.1) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  unfold gate
  rw [(D.P.gate_inner D.te Y g).bill (x := D.imageOf Q x t ⊠ y), run_par, run_id,
    dist_pack_right]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_seq, run_inv_assoc,
    run_par, run_id]

lemma invoice_duo (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    D.invoice (run (D.P.zip X Y) (x ⊠ y)) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      D.invoice x t g ^ 2 + D.invoice y t h ^ 2 := by
  simp only [invoice,gate,mul_pow]
  rw [(D.P.gate_duo D.te g h).bill (x := D.imageOf Q x t ⊠ D.imageOf R y t), run_par,
    sq_pack, add_mul]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_seq, run_inv_assoc, run_seq,
    run_par, run_id, run_swap, run_assoc, run_inv_assoc, run_par,
    D.P.ghz_prod D.E Q R le_rfl]

private lemma frame_comm {R : Type*} [GateSystem R] [Coherent R]
    {X Y Z Q : R} (p : X ◇ Y ⇝ Z) (b : X ⇝ X) (c : Y ◇ Q ⇝ Y ◇ Q)
    (a : Z ◇ Q ⇝ Z ◇ Q)
    (h : (invG assocG ⨟ p ⨷ idG) ⨟ a = (idG ⨷ c) ⨟ (invG assocG ⨟ p ⨷ idG)) :
    let t := (invG p ⨟ b ⨷ idG ⨟ p) ⨷ (idG : Q ⇝ Q)
    t ⨟ a = a ⨟ t := by
  intro t
  rw [← inv_seq_self_cancel (invG assocG ⨟ p ⨷ idG) a, h]
  unfold t
  exact (
      let cert9 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        (@Q));
      let cert17 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        (@Y));
      let cert22 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        (@Z) (@p));
      let cert26 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y));
      let cert27 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        (@Y) (@X) (@Y) (@b) cert26);
      let cert28 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert17 (@Z) cert27 (@p));
      let cert29 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert17 (@Z) cert22 cert28);
      let cert30 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q));
      let cert31 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        (@Q) (@Z) (@Q) cert29 cert30);
      let cert32 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        (@Q));
      let cert33 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert32);
      let cert34 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        (@Q));
      let cert36 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        (@Y) (@Q));
      let cert37 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34
        cert33 cert36);
      let cert38 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        (@Q) (@Z) (@Q) (@p) cert30);
      let cert39 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert34 cert9 cert37 cert38);
      let cert40 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert9 cert39);
      let cert41 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X));
      let cert44 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert32 (@X) cert32 cert41 (@c));
      let cert45 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert33 cert9 cert44 cert39);
      let cert46 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert33 cert9 cert40 cert45);
      let cert47 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert9 cert31 cert46);
      let cert48 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert9 cert46 cert31);
      let cert50 := (@Schanuel.Circuit.GateSystem.unitR (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))));
      let cert51 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert50);
      let cert52 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51);
      let cert53 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert50);
      let cert55 := (@Schanuel.Circuit.GateSystem.rightG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9);
      let cert56 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53
        cert9 cert55);
      let cert57 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        (@Q) cert50);
      let cert58 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert53 cert52 cert56 cert57);
      let cert59 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z));
      let cert60 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert51);
      let cert61 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51 (@Z) cert51 cert59 cert60);
      let cert62 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert58 cert61);
      let cert63 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert58);
      let cert64 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert9 cert62 cert63);
      let cert66 := (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9);
      let cert67 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert51);
      let cert68 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        cert51);
      let cert69 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert68);
      let cert70 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert50);
      let cert71 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70);
      let cert72 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51 cert17 cert51 cert22 cert60);
      let cert73 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert67 cert58 cert72);
      let cert74 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert50);
      let cert75 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert74);
      let cert76 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert50);
      let cert77 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34
        cert50);
      let cert78 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert50);
      let cert79 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert78);
      let cert80 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67);
      let cert81 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert17 (@Q) cert50);
      let cert82 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert77
        cert67 cert81);
      let cert83 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert17);
      let cert84 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert83
        cert50);
      let cert86 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        (@Q));
      let cert87 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert50);
      let cert88 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34
        cert50 cert83 cert50 cert86 cert87);
      let cert89 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert17 cert50);
      let cert90 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert77
        cert84 cert79 cert88 cert89);
      let cert91 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert77 cert79 cert82 cert90);
      let cert92 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert67 cert79 cert80 cert91);
      let cert93 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        (@Q) cert30);
      let cert94 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert78);
      let cert95 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert78 (@Q) cert78 cert93 cert94);
      let cert96 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert79 cert79 cert92 cert95);
      let cert97 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert84
        cert79 cert89);
      let cert98 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert17);
      let cert99 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert83
        cert50 cert34 cert50 cert98 cert87);
      let cert100 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert79
        cert84 cert77 cert97 cert99);
      let cert101 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert79 cert77 cert96 cert100);
      let cert102 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert34 cert37);
      let cert103 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34
        cert50 cert33 cert50 cert102 cert87);
      let cert104 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert77 cert76 cert101 cert103);
      let cert105 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert32 cert50);
      let cert106 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert76 cert75 cert104 cert105);
      let cert107 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert74);
      let cert108 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert74 (@X) cert74 cert41 cert107);
      let cert109 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert75 cert75 cert106 cert108);
      let cert110 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert76
        cert75 cert105);
      let cert111 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        (@X));
      let cert112 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert111 cert50);
      let cert113 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert32);
      let cert114 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert50 cert111 cert50 cert113 cert87);
      let cert115 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert32 (@X) cert50);
      let cert116 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert76
        cert112 cert71 cert114 cert115);
      let cert117 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert75
        cert76 cert71 cert110 cert116);
      let cert118 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert75 cert71 cert109 cert117);
      let cert119 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert71 cert73 cert118);
      let cert120 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert70);
      let cert121 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70 cert32 cert70 (@c) cert120);
      let cert122 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert71 cert119 cert121);
      let cert123 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71);
      let cert124 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert112 cert71 cert115);
      let cert125 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert32 (@X));
      let cert126 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert111
        cert50 cert33 cert50 cert125 cert87);
      let cert127 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert112 cert76 cert124 cert126);
      let cert128 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert71 cert76 cert123 cert127);
      let cert129 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert50 cert34 cert50 cert37 cert87);
      let cert130 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert76 cert77 cert128 cert129);
      let cert131 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert77 cert67 cert130 cert81);
      let cert132 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17);
      let cert133 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert51 cert17 cert51 cert132 cert60);
      let cert134 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        (@Y) cert51);
      let cert135 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert67 cert69 cert80 cert134);
      let cert136 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert67 cert69 cert133 cert135);
      let cert137 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert67 cert69 cert131 cert136);
      let cert138 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert69 cert122 cert137);
      let cert140 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert68 (@X) cert68 (@b) (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert68));
      let cert141 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert69 cert138 cert140);
      let cert142 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert51);
      let cert143 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        cert142);
      let cert144 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69);
      let cert145 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert69 cert134);
      let cert146 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        (@X));
      let cert147 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert146 cert51);
      let cert148 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        (@Y));
      let cert149 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert51 cert146 cert51 cert148 cert60);
      let cert150 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        (@X) cert51);
      let cert151 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert147 cert143 cert149 cert150);
      let cert152 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert67 cert143 cert145 cert151);
      let cert153 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert69 cert143 cert144 cert152);
      let cert154 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert142);
      let cert155 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        cert142 (@Y) cert142 cert26 cert154);
      let cert156 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert143 cert143 cert153 cert155);
      let cert157 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert147 cert143 cert150);
      let cert158 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        (@X));
      let cert159 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert146
        cert51 cert17 cert51 cert158 cert60);
      let cert160 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert143
        cert147 cert67 cert157 cert159);
      let cert161 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert143 cert67 cert156 cert160);
      let cert162 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert67 cert141 cert161);
      let cert163 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert51 (@Z) cert51 (@p) cert60);
      let cert164 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert52 cert162 cert163);
      let cert165 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert50);
      let cert166 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert165);
      let cert167 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52);
      let cert168 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53
        cert52 cert57);
      let cert169 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        (@Z));
      let cert170 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert169 cert50);
      let cert171 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        (@Q));
      let cert172 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert50 cert169 cert50 cert171 cert87);
      let cert173 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        (@Z) cert50);
      let cert174 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53
        cert170 cert166 cert172 cert173);
      let cert175 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert53 cert166 cert168 cert174);
      let cert176 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert52 cert166 cert167 cert175);
      let cert177 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert165);
      let cert178 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert165 (@Q) cert165 cert30 cert177);
      let cert179 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert166 cert166 cert176 cert178);
      let cert180 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert170 cert166 cert173);
      let cert181 := (@Schanuel.Circuit.GateSystem.swapG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        (@Z));
      let cert182 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert169
        cert50 cert9 cert50 cert181 cert87);
      let cert183 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert166
        cert170 cert53 cert180 cert182);
      let cert184 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert166 cert53 cert179 cert183);
      let cert185 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert53 cert9 cert184 cert55);
      let cert186 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert9 cert164 cert185);
      let cert187 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert9 cert64 cert186);
      let cert189 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert69 cert73 cert135);
      let cert190 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert69 cert189 cert140);
      let cert191 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert67 cert71 cert133 cert118);
      let cert192 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert67 cert71 cert161 cert191);
      let cert193 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert71 cert190 cert192);
      let cert194 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert71 cert193 cert121);
      let cert195 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert67 cert194 cert131);
      let cert196 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert52 cert195 cert163);
      let cert197 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert9 cert196 cert185);
      let cert198 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert67 cert190 cert161);
      let cert199 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert52 cert198 cert163);
      let cert200 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert53 cert52 cert184 cert57);
      let cert201 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert199 cert200);
      let cert202 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert67 cert201 cert72);
      let cert203 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert71 cert202 cert118);
      let cert204 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert71 cert203 cert121);
      let cert205 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert67 cert204 cert131);
      let cert206 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert52 cert205 cert163);
      let cert207 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert9 cert206 cert185);
      let cert208 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        (@Q) cert17 (@Q) cert22 cert93);
      let cert209 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert34 cert33 cert208 cert102);
      let cert210 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert33 cert9 cert209 cert45);
      let cert211 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert9 cert31 cert210);
      let cert214 := (@_root_.Eq.refl cert66 cert31);
      let cert216 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34
        cert9 cert38);
      let cert228 := (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert33 cert9 cert40 cert209 cert45 cert45 (@_root_.Eq.trans (@Schanuel.Circuit.GateSystem.Gate (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert33) cert40 (@Schanuel.Circuit.GateSystem.seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert34 cert33 cert216 cert102) cert209
        (@Schanuel.Circuit.invG_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33 cert34 cert9
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert37
        cert38) (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert34 cert33 cert216 cert208 cert102 cert102 (@Schanuel.Circuit.invG_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert17 (@Z) (@Q) (@Q) (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) (@p) cert30) (@_root_.Eq.refl
        (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert33)
        cert102))) (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert33 cert9) cert45));
      let cert231 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert53 cert206 cert184);
      let cert233 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert53 cert199 cert184);
      let cert235 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert199 cert167);
      let cert238 := (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52);
      let cert239 := (@_root_.Eq.refl cert238 cert58);
      let cert240 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert67 cert73 cert80);
      let cert242 := (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67);
      let cert245 := (@_root_.Eq.symm cert242 cert240 cert73 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73));
      let cert246 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert69 cert190 cert144);
      let cert251 := (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69);
      let cert266 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert76 cert202 cert104);
      let cert267 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert77 cert202 cert101);
      let cert268 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert67 cert202 cert80);
      let cert280 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert76 cert204 cert128);
      let cert283 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert71 cert204 cert123);
      let cert287 := (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71);
      let cert292 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert77 cert204 cert130);
      let cert294 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert206 cert167);
      let cert313 := (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@Z) cert17) cert22);
      let cert316 := (∀ (xarg1 : (@R)), (Sort 1));
      let cert401 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert329 := (@_root_.Prod (@xarg1 (@Q)) (@_root_.PUnit));
      let cert330 := (@_root_.Prod (@xarg1 (@Z)) cert329);
      let cert344 := (@fun (xarg4 : (@xarg1 (@Z))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert400 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      let cert342 := (@fun (xarg4 : cert330) => let cert340 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q) cert50 (((@xarg4)).2).1 cert339);
      let cert341 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert51 ((@xarg4)).1 cert340);
      cert341);
      let cert346 := (@fun (xarg4 : cert329) => (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q) cert50 ((@xarg4)).1 cert339));
      let cert350 := (@fun (xarg4 : (@_root_.PUnit)) => cert339);
      let cert376 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert50 cert339);
      (@fun (xarg3 : cert322) => let cert348 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@Z));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      let cert353 := (@Schanuel.Circuit.Checks.richVac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3));
      let cert354 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert50 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Q)) (@_root_.PUnit) cert349 cert350 cert351 cert353);
      let cert355 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Z)) cert329 cert344 cert346 cert348 cert354);
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert52 (@xarg1)
        (@xarg2) (@xarg3) cert330 cert342 cert200 cert61 cert355 (@fun (xarg4 : cert330) => let cert340 :=
        (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q)
        cert50 (((@xarg4)).2).1 cert339);
      let cert341 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert51 ((@xarg4)).1 cert340);
      let cert359 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert52 cert52 cert61 cert341);
      let cert361 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) (@Q) ((@xarg4)).1 (((@xarg4)).2).1);
      let cert362 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert9 cert50 cert361 cert339);
      let cert363 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert50 ((@xarg4)).1 cert339);
      let cert364 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert165 (((@xarg4)).2).1 cert363);
      let cert369 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Z) (@Q) cert50 ((@xarg4)).1 (((@xarg4)).2).1 cert339);
      let cert371 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) (@Z) (((@xarg4)).2).1 ((@xarg4)).1);
      let cert372 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert169 cert50 cert371 cert339);
      let cert378 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Q) (@Z) cert50 (((@xarg4)).2).1 ((@xarg4)).1 cert339);
      let cert382 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Q) (((@xarg4)).2).1);
      let cert390 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert166 cert53 (@xarg1) (@xarg2) cert179 cert183 cert341 cert364 cert362 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert166 cert166 (@xarg1) (@xarg2) cert176 cert178
        cert341 cert364 cert364 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert52 cert52 cert166 (@xarg1) (@xarg2) cert167 cert175 cert341 cert341 cert364
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert52 cert341) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert52 cert53 cert166 (@xarg1) (@xarg2) cert168 cert174 cert341 cert362 cert364 (@Schanuel.Circuit.Checks.ev_inv
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53 cert52 (@xarg1) (@xarg2) cert57 cert362 cert341
        cert369) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53
        cert170 cert166 (@xarg1) (@xarg2) cert172 cert173 cert362 cert372 cert364 (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert50 cert169 cert50 (@xarg1) (@xarg2) cert171
        cert87 cert361 cert339 cert371 cert339 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Z) (@Q) ((@xarg4)).1 (((@xarg4)).2).1) cert376)
        cert378))) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert165 (@Q) cert165 (@xarg1) (@xarg2) cert30 cert177 (((@xarg4)).2).1 cert363 (((@xarg4)).2).1 cert363 cert382
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert165 cert363))) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert166 cert170 cert53 (@xarg1) (@xarg2) cert180 cert182 cert364 cert372 cert362 (@Schanuel.Circuit.Checks.ev_inv
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert170 cert166 (@xarg1) (@xarg2) cert173 cert372
        cert364 cert378) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert169 cert50 cert9 cert50 (@xarg1) (@xarg2) cert181 cert87 cert371 cert339 cert361 cert339
        (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@Q) (@Z) (((@xarg4)).2).1 ((@xarg4)).1) cert376)));
      let cert392 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Z) ((@xarg4)).1);
      let cert393 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert51 cert340);
      let cert394 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51 (@Z) cert51 (@xarg1) (@xarg2) cert59 cert60 ((@xarg4)).1 cert340 ((@xarg4)).1 cert340 cert392 cert393);
      (@_root_.Eq.trans (@xarg1 cert52) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert52 cert52 cert200 cert341) cert341 cert359 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert53 cert52 (@xarg1) (@xarg2) cert184 cert57
        cert341 cert362 cert341 cert390 cert369) (@_root_.Eq.symm (@xarg1 cert52) cert359 cert341 cert394))))));
      cert400);
      let cert402 := (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert52
        cert52 cert200 cert61 cert401);
      let cert412 := (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert52) cert163);
      let cert415 := (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert52 cert9) cert185);
      let cert420 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9);
      let cert421 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert9 cert9 cert185 cert420);
      let cert422 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert52 cert9 cert61 cert185);
      let cert438 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert329 := (@_root_.Prod (@xarg1 (@Q)) (@_root_.PUnit));
      let cert330 := (@_root_.Prod (@xarg1 (@Z)) cert329);
      let cert344 := (@fun (xarg4 : (@xarg1 (@Z))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert437 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      let cert342 := (@fun (xarg4 : cert330) => let cert340 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q) cert50 (((@xarg4)).2).1 cert339);
      let cert341 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert51 ((@xarg4)).1 cert340);
      cert341);
      let cert346 := (@fun (xarg4 : cert329) => (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q) cert50 ((@xarg4)).1 cert339));
      let cert350 := (@fun (xarg4 : (@_root_.PUnit)) => cert339);
      let cert376 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert50 cert339);
      (@fun (xarg3 : cert322) => let cert348 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@Z));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      let cert353 := (@Schanuel.Circuit.Checks.richVac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3));
      let cert354 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert50 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Q)) (@_root_.PUnit) cert349 cert350 cert351 cert353);
      let cert355 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Z)) cert329 cert344 cert346 cert348 cert354);
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert9 (@xarg1)
        (@xarg2) (@xarg3) cert330 cert342 cert421 cert422 cert355 (@fun (xarg4 : cert330) => let cert340 :=
        (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q)
        cert50 (((@xarg4)).2).1 cert339);
      let cert341 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert51 ((@xarg4)).1 cert340);
      let cert361 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) (@Q) ((@xarg4)).1 (((@xarg4)).2).1);
      let cert425 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert52 cert9 cert422 cert341);
      let cert362 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert9 cert50 cert361 cert339);
      let cert363 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert50 ((@xarg4)).1 cert339);
      let cert364 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert165 (((@xarg4)).2).1 cert363);
      let cert369 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Z) (@Q) cert50 ((@xarg4)).1 (((@xarg4)).2).1 cert339);
      let cert371 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) (@Z) (((@xarg4)).2).1 ((@xarg4)).1);
      let cert372 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert169 cert50 cert371 cert339);
      let cert378 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Q) (@Z) cert50 (((@xarg4)).2).1 ((@xarg4)).1 cert339);
      let cert382 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Q) (((@xarg4)).2).1);
      let cert390 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert166 cert53 (@xarg1) (@xarg2) cert179 cert183 cert341 cert364 cert362 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert166 cert166 (@xarg1) (@xarg2) cert176 cert178
        cert341 cert364 cert364 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert52 cert52 cert166 (@xarg1) (@xarg2) cert167 cert175 cert341 cert341 cert364
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert52 cert341) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert52 cert53 cert166 (@xarg1) (@xarg2) cert168 cert174 cert341 cert362 cert364 (@Schanuel.Circuit.Checks.ev_inv
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53 cert52 (@xarg1) (@xarg2) cert57 cert362 cert341
        cert369) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53
        cert170 cert166 (@xarg1) (@xarg2) cert172 cert173 cert362 cert372 cert364 (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert50 cert169 cert50 (@xarg1) (@xarg2) cert171
        cert87 cert361 cert339 cert371 cert339 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Z) (@Q) ((@xarg4)).1 (((@xarg4)).2).1) cert376)
        cert378))) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert165 (@Q) cert165 (@xarg1) (@xarg2) cert30 cert177 (((@xarg4)).2).1 cert363 (((@xarg4)).2).1 cert363 cert382
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert165 cert363))) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert166 cert170 cert53 (@xarg1) (@xarg2) cert180 cert182 cert364 cert372 cert362 (@Schanuel.Circuit.Checks.ev_inv
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert170 cert166 (@xarg1) (@xarg2) cert173 cert372
        cert364 cert378) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert169 cert50 cert9 cert50 (@xarg1) (@xarg2) cert181 cert87 cert371 cert339 cert361 cert339
        (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@Q) (@Z) (((@xarg4)).2).1 ((@xarg4)).1) cert376)));
      let cert428 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert53 cert9 (@xarg1) (@xarg2) cert184 cert55 cert341 cert362 cert361 cert390 (@Schanuel.Circuit.Wires.run_right
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert361));
      let cert392 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Z) ((@xarg4)).1);
      let cert393 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert51 cert340);
      let cert394 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert51 (@Z) cert51 (@xarg1) (@xarg2) cert59 cert60 ((@xarg4)).1 cert340 ((@xarg4)).1 cert340 cert392 cert393);
      (@_root_.Eq.trans (@xarg1 cert9) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert52 cert9 cert421 cert341) cert361 cert425 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert9 cert9 (@xarg1) (@xarg2) cert185 cert420
        cert341 cert361 cert361 cert428 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert361)) (@_root_.Eq.symm (@xarg1 cert9) cert425
        cert361 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52 cert52
        cert9 (@xarg1) (@xarg2) cert61 cert185 cert341 cert341 cert361 cert394 cert428)))))));
      cert437);
      let cert441 := (@Schanuel.Circuit.GateSystem.idG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32);
      let cert442 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70 cert32 cert70 cert441 cert120);
      let cert443 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert112
        cert76 cert75 cert126 cert105);
      let cert444 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert112 cert75 cert124 cert443);
      let cert445 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert71 cert75 cert442 cert444);
      let cert446 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert71 cert75 cert118 cert445);
      let cert447 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert75 cert73 cert446);
      let cert450 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert75 cert71 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert75 cert75 cert447 (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@X) cert74 (@X) cert74 (@b) cert107)) cert117);
      let cert452 := (@Schanuel.Circuit.GateSystem.assocG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        (@Q) cert50);
      let cert453 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert74 (@X) cert68 cert41 cert452);
      let cert454 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert75
        cert69 cert67 cert453 cert161);
      let cert455 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert75 cert67 cert444 cert454);
      let cert456 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert67 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert71 cert450 cert121) cert455);
      let cert459 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert67 cert67 cert131 cert133);
      let cert460 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert71 cert67 cert442 cert455);
      let cert556 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert462 := (@_root_.Prod (@xarg1 (@Y)) (@xarg1 (@Q)));
      let cert464 := (@_root_.Prod (@xarg1 (@X)) (@_root_.PUnit));
      let cert465 := (@_root_.Prod cert462 cert464);
      let cert476 := (@fun (xarg4 : (@xarg1 (@Y))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert479 := (@fun (xarg4 : (@xarg1 (@X))) => (@xarg4));
      let cert555 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      let cert471 := (@fun (xarg4 : cert465) => let cert468 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y) (@Q) (((@xarg4)).1).1 (((@xarg4)).1).2);
      let cert469 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert50 (((@xarg4)).2).1 cert339);
      let cert470 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert70 cert468 cert469);
      cert470);
      let cert350 := (@fun (xarg4 : (@_root_.PUnit)) => cert339);
      let cert376 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert50 cert339);
      (@fun (xarg3 : cert322) => let cert477 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@Y));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      let cert480 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@X));
      let cert353 := (@Schanuel.Circuit.Checks.richVac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3));
      let cert482 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70 (@xarg1) (@xarg2) (@xarg3) cert462 cert464 (@fun (xarg4 : cert462) => (@Schanuel.Circuit.Wiring.pack (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y) (@Q) ((@xarg4)).1 ((@xarg4)).2))
        (@fun (xarg4 : cert464) => let cert474 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@X) cert50 ((@xarg4)).1 cert339);
      cert474) (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y) (@Q)
        (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Y)) (@xarg1 (@Q)) cert476 cert349 cert477 cert351)
        (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X) cert50
        (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@X)) (@_root_.PUnit) cert479 cert350 cert480 cert353));
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert67 (@xarg1)
        (@xarg2) (@xarg3) cert465 cert471 cert459 cert460 cert482 (@fun (xarg4 : cert465) => let cert468 :=
        (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y)
        (@Q) (((@xarg4)).1).1 (((@xarg4)).1).2);
      let cert469 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert50 (((@xarg4)).2).1 cert339);
      let cert470 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert70 cert468 cert469);
      let cert485 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) (@Y) (((@xarg4)).2).1 (((@xarg4)).1).1);
      let cert486 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 (((@xarg4)).1).2 cert339);
      let cert487 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert51 cert485 cert486);
      let cert488 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert71 cert67 cert460 cert470);
      let cert489 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 (@Q) cert485 (((@xarg4)).1).2);
      let cert490 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert34 cert50 cert489 cert339);
      let cert491 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert32 (((@xarg4)).2).1 cert468);
      let cert492 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert33 cert50 cert491 cert339);
      let cert494 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 (@X) cert468 (((@xarg4)).2).1);
      let cert495 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert111 cert50 cert494 cert339);
      let cert497 := (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert112
        cert71 (@xarg1) (@xarg2) cert115 cert495 cert470 (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert32 (@X) cert50 cert468 (((@xarg4)).2).1 cert339));
      let cert499 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert111
        cert50 cert33 cert50 (@xarg1) (@xarg2) cert125 cert87 cert494 cert339 cert491 cert339
        (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert32 (@X) cert468 (((@xarg4)).2).1) cert376);
      let cert507 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert77 cert67 (@xarg1) (@xarg2) cert130 cert81 cert470 cert490 cert487 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert76 cert77 (@xarg1) (@xarg2) cert128 cert129
        cert470 cert492 cert490 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert71 cert71 cert76 (@xarg1) (@xarg2) cert123 cert127 cert470 cert470 cert492
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert71 cert470) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert71 cert112 cert76 (@xarg1) (@xarg2) cert124 cert126 cert470 cert495 cert492 cert497 cert499))
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33 cert50 cert34
        cert50 (@xarg1) (@xarg2) cert37 cert87 cert491 cert339 cert489 cert339 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert33 (@xarg1) (@xarg2) cert36 cert489 cert491
        (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@X) (@Y) (@Q) (((@xarg4)).2).1 (((@xarg4)).1).1 (((@xarg4)).1).2)) cert376)) (@Schanuel.Circuit.Wires.run_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@Q) cert50 cert485
        (((@xarg4)).1).2 cert339));
      let cert509 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert51 cert486);
      let cert510 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert51 cert17 cert51 (@xarg1) (@xarg2) cert132 cert60 cert485 cert486 cert485 cert486
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert17 cert485) cert509);
      let cert514 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70 cert32 cert70 (@xarg1) (@xarg2) cert441 cert120 cert468 cert469 cert468 cert469
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert32 cert468) (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) cert70 cert469));
      let cert515 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert50 cert468 cert339);
      let cert516 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert74 (((@xarg4)).2).1 cert515);
      let cert519 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert112 cert75 (@xarg1) (@xarg2) cert124 cert443 cert470 cert495 cert516 cert497 (@Schanuel.Circuit.Checks.ev_seq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert112 cert76 cert75 (@xarg1) (@xarg2) cert126
        cert105 cert495 cert492 cert516 cert499 (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X) cert32 cert50 (((@xarg4)).2).1 cert468 cert339)));
      let cert520 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert51 (((@xarg4)).1).1 cert486);
      let cert521 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert68 (((@xarg4)).2).1 cert520);
      let cert524 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert74 (@X) cert68 (@xarg1) (@xarg2) cert41 cert452 (((@xarg4)).2).1 cert515 (((@xarg4)).2).1 cert520
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X)
        (((@xarg4)).2).1) (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Y) (@Q) cert50 (((@xarg4)).1).1 (((@xarg4)).1).2 cert339));
      let cert525 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert51 (((@xarg4)).2).1 cert486);
      let cert526 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert142 (((@xarg4)).1).1 cert525);
      let cert528 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@X) (@Y) cert51 (((@xarg4)).2).1 (((@xarg4)).1).1 cert486);
      let cert530 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) (@X) (((@xarg4)).1).1 (((@xarg4)).2).1);
      let cert531 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert146 cert51 cert530 cert486);
      let cert534 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Y) (@X) cert51 (((@xarg4)).1).1 (((@xarg4)).2).1 cert486);
      (@_root_.Eq.trans (@xarg1 cert67) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert71 cert67 cert459 cert470) cert487 cert488 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert67 cert67 (@xarg1) (@xarg2) cert131 cert133
        cert470 cert487 cert487 cert507 cert510) (@_root_.Eq.symm (@xarg1 cert67) cert488 cert487
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert71 cert67
        (@xarg1) (@xarg2) cert442 cert455 cert470 cert470 cert487 cert514 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert75 cert67 (@xarg1) (@xarg2) cert444 cert454
        cert470 cert516 cert487 cert519 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert75 cert69 cert67 (@xarg1) (@xarg2) cert453 cert161 cert516 cert521
        cert487 cert524 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert69 cert143 cert67 (@xarg1) (@xarg2) cert156 cert160 cert521 cert526 cert487 (@Schanuel.Circuit.Checks.ev_seq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert143 cert143 (@xarg1) (@xarg2) cert153
        cert155 cert521 cert526 cert526 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert69 cert69 cert143 (@xarg1) (@xarg2) cert144 cert152 cert521 cert521
        cert526 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert69 cert521) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert69 cert67 cert143 (@xarg1) (@xarg2) cert145 cert151 cert521 cert487 cert526
        (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert69
        (@xarg1) (@xarg2) cert134 cert487 cert521 cert528) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert147 cert143 (@xarg1) (@xarg2) cert149 cert150 cert487 cert531
        cert526 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 cert51
        cert146 cert51 (@xarg1) (@xarg2) cert148 cert60 cert485 cert486 cert530 cert486 (@Schanuel.Circuit.Wires.run_swap
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X) (@Y) (((@xarg4)).2).1
        (((@xarg4)).1).1) cert509) cert534))) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@Y) cert142 (@Y) cert142 (@xarg1) (@xarg2) cert26 cert154 (((@xarg4)).1).1
        cert525 (((@xarg4)).1).1 cert525 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Y) (((@xarg4)).1).1) (@Schanuel.Circuit.Wires.run_id
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert142 cert525)))
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert143 cert147
        cert67 (@xarg1) (@xarg2) cert157 cert159 cert526 cert531 cert487 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert147 cert143 (@xarg1) (@xarg2) cert150 cert531 cert526
        cert534) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert146
        cert51 cert17 cert51 (@xarg1) (@xarg2) cert158 cert60 cert530 cert486 cert485 cert486
        (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@Y) (@X) (((@xarg4)).1).1 (((@xarg4)).2).1) cert509))))))))))));
      cert555);
      let cert558 := (@Schanuel.Circuit.GateSystem.pair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert68
        cert50);
      let cert559 := (@Schanuel.Circuit.GateSystem.rightG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert68);
      let cert560 := (@Schanuel.Circuit.GateSystem.invG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert558 cert68 cert559);
      let cert561 := (@Schanuel.Circuit.GateSystem.rightG (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@Q));
      let cert562 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y)
        cert51 (@Y) (@Q) cert26 cert561);
      let cert563 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert68
        cert50 cert32 cert50 cert562 cert87);
      let cert564 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert68
        cert558 cert74 cert560 cert563);
      let cert565 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert71 cert71 cert192 cert442);
      let cert566 := (@Schanuel.Circuit.GateSystem.par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert68 (@X) cert74 cert41 cert564);
      let cert567 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69
        cert75 cert71 cert566 cert117);
      let cert682 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert329 := (@_root_.Prod (@xarg1 (@Q)) (@_root_.PUnit));
      let cert568 := (@_root_.Prod (@xarg1 (@Y)) cert329);
      let cert569 := (@_root_.Prod (@xarg1 (@X)) cert568);
      let cert479 := (@fun (xarg4 : (@xarg1 (@X))) => (@xarg4));
      let cert476 := (@fun (xarg4 : (@xarg1 (@Y))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert681 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      let cert346 := (@fun (xarg4 : cert329) => (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q) cert50 ((@xarg4)).1 cert339));
      let cert350 := (@fun (xarg4 : (@_root_.PUnit)) => cert339);
      let cert376 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert50 cert339);
      (@fun (xarg3 : cert322) => let cert480 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@X));
      let cert477 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Y));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      let cert353 := (@Schanuel.Circuit.Checks.richVac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3));
      let cert354 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert50 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Q)) (@_root_.PUnit) cert349 cert350 cert351 cert353);
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert71 (@xarg1)
        (@xarg2) (@xarg3) cert569 (@fun (xarg4 : cert569) => let cert571 := ((((@xarg4)).2).2).1;
      let cert572 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 cert571 cert339);
      let cert573 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert51 (((@xarg4)).2).1 cert572);
      let cert574 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert68 ((@xarg4)).1 cert573);
      cert574) cert565 cert567 (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@X) cert68 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@X)) cert568 cert479 (@fun (xarg4 : cert568) => let
        cert340 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 (((@xarg4)).2).1 cert339);
      (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y)
        cert51 ((@xarg4)).1 cert340)) cert480 (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@Y) cert51 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Y)) cert329 cert476 cert346
        cert477 cert354)) (@fun (xarg4 : cert569) => let cert571 := ((((@xarg4)).2).2).1;
      let cert572 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 cert571 cert339);
      let cert573 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert51 (((@xarg4)).2).1 cert572);
      let cert574 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert68 ((@xarg4)).1 cert573);
      let cert582 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) (@Q) (((@xarg4)).2).1 cert571);
      let cert474 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert50 ((@xarg4)).1 cert339);
      let cert583 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert70 cert582 cert474);
      let cert584 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert69 cert71 cert567 cert574);
      let cert585 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) (@Y) ((@xarg4)).1 (((@xarg4)).2).1);
      let cert586 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert51 cert585 cert572);
      let cert587 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert51 ((@xarg4)).1 cert572);
      let cert588 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert142 (((@xarg4)).2).1 cert587);
      let cert592 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) (@X) (((@xarg4)).2).1 ((@xarg4)).1);
      let cert593 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert146 cert51 cert592 cert572);
      let cert595 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert51 cert572);
      let cert597 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Y) (@X) cert51 (((@xarg4)).2).1 ((@xarg4)).1 cert572);
      let cert601 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Y) (((@xarg4)).2).1);
      let cert612 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert50 cert582 cert339);
      let cert613 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert74 ((@xarg4)).1 cert612);
      let cert614 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert32 ((@xarg4)).1 cert582);
      let cert615 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert33 cert50 cert614 cert339);
      let cert616 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 (@Q) cert585 cert571);
      let cert617 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert34 cert50 cert616 cert339);
      let cert618 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert50 cert585 cert339);
      let cert619 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert78 cert571 cert618);
      let cert623 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert17 cert571 cert585);
      let cert624 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert83 cert50 cert623 cert339);
      let cert627 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Q) cert17 cert50 cert571 cert585 cert339);
      let cert646 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@X) cert32 cert50 ((@xarg4)).1 cert582 cert339);
      let cert648 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@X) ((@xarg4)).1);
      let cert653 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 (@X) cert582 ((@xarg4)).1);
      let cert659 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert75
        cert76 cert71 (@xarg1) (@xarg2) cert110 cert116 cert613 cert615 cert583 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert76 cert75 (@xarg1) (@xarg2) cert105 cert615 cert613
        cert646) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert76
        cert112 cert71 (@xarg1) (@xarg2) cert114 cert115 cert615 (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 cert111 cert50 cert653 cert339) cert583
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33 cert50 cert111
        cert50 (@xarg1) (@xarg2) cert113 cert87 cert614 cert339 cert653 cert339 (@Schanuel.Circuit.Wires.run_swap (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X) cert32 ((@xarg4)).1 cert582)
        cert376) (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert32 (@X) cert50 cert582 ((@xarg4)).1 cert339)));
      let cert667 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert68 cert50 cert573 cert339);
      (@_root_.Eq.trans (@xarg1 cert71) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert69 cert71 cert565 cert574) cert583 cert584 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert71 cert71 (@xarg1) (@xarg2) cert192 cert442
        cert574 cert583 cert583 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert69 cert67 cert71 (@xarg1) (@xarg2) cert161 cert191 cert574 cert586 cert583
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert143 cert67
        (@xarg1) (@xarg2) cert156 cert160 cert574 cert588 cert586 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert69 cert143 cert143 (@xarg1) (@xarg2) cert153 cert155 cert574 cert588
        cert588 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert69
        cert143 (@xarg1) (@xarg2) cert144 cert152 cert574 cert574 cert588 (@Schanuel.Circuit.Wires.run_id (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert69 cert574)
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert67 cert143
        (@xarg1) (@xarg2) cert145 cert151 cert574 cert586 cert588 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert69 (@xarg1) (@xarg2) cert134 cert586 cert574
        (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@X) (@Y) cert51 ((@xarg4)).1 (((@xarg4)).2).1 cert572)) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert147 cert143 (@xarg1) (@xarg2) cert149 cert150 cert586 cert593
        cert588 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 cert51
        cert146 cert51 (@xarg1) (@xarg2) cert148 cert60 cert585 cert572 cert592 cert572 (@Schanuel.Circuit.Wires.run_swap
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X) (@Y) ((@xarg4)).1
        (((@xarg4)).2).1) cert595) cert597))) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@Y) cert142 (@Y) cert142 (@xarg1) (@xarg2) cert26 cert154 (((@xarg4)).2).1
        cert587 (((@xarg4)).2).1 cert587 cert601 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert142 cert587))) (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert143 cert147 cert67 (@xarg1) (@xarg2) cert157 cert159
        cert588 cert593 cert586 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert147 cert143 (@xarg1) (@xarg2) cert150 cert593 cert588 cert597) (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert146 cert51 cert17 cert51 (@xarg1) (@xarg2) cert158
        cert60 cert592 cert572 cert585 cert572 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Y) (@X) (((@xarg4)).2).1 ((@xarg4)).1) cert595)))
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert67 cert71
        (@xarg1) (@xarg2) cert133 cert118 cert586 cert586 cert583 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert17 cert51 cert17 cert51 (@xarg1) (@xarg2) cert132 cert60 cert585 cert572
        cert585 cert572 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) cert17 cert585) cert595) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert75 cert71 (@xarg1) (@xarg2) cert109 cert117 cert586 cert613
        cert583 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert75
        cert75 (@xarg1) (@xarg2) cert106 cert108 cert586 cert613 cert613 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert76 cert75 (@xarg1) (@xarg2) cert104 cert105
        cert586 cert615 cert613 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert67 cert77 cert76 (@xarg1) (@xarg2) cert101 cert103 cert586 cert617 cert615
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert79 cert77
        (@xarg1) (@xarg2) cert96 cert100 cert586 cert619 cert617 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert79 cert79 (@xarg1) (@xarg2) cert92 cert95 cert586 cert619 cert619
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert67 cert79
        (@xarg1) (@xarg2) cert80 cert91 cert586 cert586 cert619 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert67 cert586) (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert77 cert79 (@xarg1) (@xarg2) cert82 cert90
        cert586 cert617 cert619 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert77 cert67 (@xarg1) (@xarg2) cert81 cert617 cert586 (@Schanuel.Circuit.Wires.run_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@Q) cert50 cert585 cert571
        cert339)) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert77
        cert84 cert79 (@xarg1) (@xarg2) cert88 cert89 cert617 cert624 cert619 (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert50 cert83 cert50 (@xarg1) (@xarg2) cert86 cert87
        cert616 cert339 cert623 cert339 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@Q) cert585 cert571) cert376) cert627)))
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q) cert78 (@Q)
        cert78 (@xarg1) (@xarg2) cert93 cert94 cert571 cert618 cert571 cert618 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q) (@Q) (@xarg1) (@xarg2) cert30 cert571 cert571
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Q)
        cert571)) (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert78 cert618))) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert79 cert84 cert77 (@xarg1) (@xarg2) cert97 cert99 cert619 cert624 cert617
        (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert84 cert79
        (@xarg1) (@xarg2) cert89 cert624 cert619 cert627) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert83 cert50 cert34 cert50 (@xarg1) (@xarg2) cert98 cert87 cert623 cert339
        cert616 cert339 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Q) cert17 cert571 cert585) cert376))) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert34 cert50 cert33 cert50 (@xarg1) (@xarg2) cert102 cert87 cert616 cert339
        cert614 cert339 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert33 cert34 (@xarg1) (@xarg2) cert37 cert614 cert616 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert34 cert33 (@xarg1) (@xarg2) cert36 cert616 cert614
        (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@X) (@Y) (@Q) ((@xarg4)).1 (((@xarg4)).2).1 cert571))) cert376)) cert646) (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X) cert74 (@X) cert74 (@xarg1) (@xarg2) cert41 cert107
        ((@xarg4)).1 cert612 ((@xarg4)).1 cert612 cert648 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert74 cert612))) cert659)))
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32 cert70 cert32
        cert70 (@xarg1) (@xarg2) cert441 cert120 cert582 cert474 cert582 cert474 (@Schanuel.Circuit.Wires.run_id (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert32 cert582)
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert70 cert474))) (@_root_.Eq.symm (@xarg1 cert71) cert584 cert583 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert75 cert71 (@xarg1) (@xarg2) cert566 cert117
        cert574 cert613 cert583 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@X) cert68 (@X) cert74 (@xarg1) (@xarg2) cert41 cert564 ((@xarg4)).1 cert573 ((@xarg4)).1 cert612 cert648
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert68 cert558 cert74
        (@xarg1) (@xarg2) cert560 cert563 cert573 cert667 cert612 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert558 cert68 (@xarg1) (@xarg2) cert559 cert667 cert573
        (@Schanuel.Circuit.Wires.run_right (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert68 cert573)) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert68 cert50 cert32 cert50 (@xarg1) (@xarg2) cert562 cert87 cert573 cert339 cert582 cert339
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y) cert51 (@Y) (@Q)
        (@xarg1) (@xarg2) cert26 cert561 (((@xarg4)).2).1 cert572 (((@xarg4)).2).1 cert571 cert601
        (@Schanuel.Circuit.Wires.run_right (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@Q) cert571)) cert376))) cert659)))))));
      cert681);
      let cert684 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert69 cert75 cert135 cert566);
      let cert685 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67
        cert67 cert75 cert133 cert446);
      let cert782 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert686 := (@_root_.Prod (@xarg1 (@X)) (@xarg1 (@Y)));
      let cert329 := (@_root_.Prod (@xarg1 (@Q)) (@_root_.PUnit));
      let cert687 := (@_root_.Prod cert686 cert329);
      let cert479 := (@fun (xarg4 : (@xarg1 (@X))) => (@xarg4));
      let cert476 := (@fun (xarg4 : (@xarg1 (@Y))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert781 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      let cert346 := (@fun (xarg4 : cert329) => (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Q) cert50 ((@xarg4)).1 cert339));
      let cert350 := (@fun (xarg4 : (@_root_.PUnit)) => cert339);
      let cert376 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert50 cert339);
      (@fun (xarg3 : cert322) => let cert480 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@X));
      let cert477 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Y));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      let cert353 := (@Schanuel.Circuit.Checks.richVac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3));
      let cert354 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q)
        cert50 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Q)) (@_root_.PUnit) cert349 cert350 cert351 cert353);
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert75 (@xarg1)
        (@xarg2) (@xarg3) cert687 (@fun (xarg4 : cert687) => let cert688 := (@Schanuel.Circuit.Wiring.pack (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@X) (@Y) (((@xarg4)).1).1
        (((@xarg4)).1).2);
      let cert340 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 (((@xarg4)).2).1 cert339);
      let cert689 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert51 cert688 cert340);
      cert689) cert684 cert685 (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert17 cert51 (@xarg1) (@xarg2) (@xarg3) cert686 cert329 (@fun (xarg4 : cert686) =>
        (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@X)
        (@Y) ((@xarg4)).1 ((@xarg4)).2)) cert346 (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@X) (@Y) (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@X)) (@xarg1 (@Y)) cert479
        cert476 cert480 cert477) cert354) (@fun (xarg4 : cert687) => let cert688 := (@Schanuel.Circuit.Wiring.pack (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@X) (@Y) (((@xarg4)).1).1
        (((@xarg4)).1).2);
      let cert340 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 (((@xarg4)).2).1 cert339);
      let cert689 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert51 cert688 cert340);
      let cert697 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) (@Q) (((@xarg4)).1).2 (((@xarg4)).2).1);
      let cert698 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert50 cert697 cert339);
      let cert699 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert74 (((@xarg4)).1).1 cert698);
      let cert700 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert67 cert75 cert685 cert689);
      let cert701 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert51 (((@xarg4)).1).2 cert340);
      let cert702 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert68 (((@xarg4)).1).1 cert701);
      let cert703 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert67 cert689);
      let cert706 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@X) (((@xarg4)).1).1);
      let cert707 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert68 cert50 cert701 cert339);
      let cert393 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert51 cert340);
      let cert719 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert50 (((@xarg4)).1).1 cert339);
      let cert720 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert70 cert697 cert719);
      let cert721 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert32 (((@xarg4)).1).1 cert697);
      let cert722 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert33 cert50 cert721 cert339);
      let cert723 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 (@Q) cert688 (((@xarg4)).2).1);
      let cert724 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert34 cert50 cert723 cert339);
      let cert725 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert50 cert688 cert339);
      let cert726 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert78 (((@xarg4)).2).1 cert725);
      let cert729 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert17 (((@xarg4)).2).1 cert688);
      let cert730 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert83 cert50 cert729 cert339);
      let cert733 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Q) cert17 cert50 (((@xarg4)).2).1 cert688 cert339);
      let cert382 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Q) (((@xarg4)).2).1);
      let cert751 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@X) cert32 cert50 (((@xarg4)).1).1 cert697 cert339);
      let cert757 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 (@X) cert697 (((@xarg4)).1).1);
      let cert758 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert111 cert50 cert757 cert339);
      let cert761 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) cert32 (@X) cert50 cert697 (((@xarg4)).1).1 cert339);
      (@_root_.Eq.trans (@xarg1 cert75) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert67 cert75 cert684 cert689) cert699 cert700 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert69 cert75 (@xarg1) (@xarg2) cert135 cert566
        cert689 cert702 cert699 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert67 cert67 cert69 (@xarg1) (@xarg2) cert80 cert134 cert689 cert689 cert702 cert703
        (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@X) (@Y) cert51 (((@xarg4)).1).1 (((@xarg4)).1).2 cert340)) (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X) cert68 (@X) cert74 (@xarg1) (@xarg2) cert41 cert564
        (((@xarg4)).1).1 cert701 (((@xarg4)).1).1 cert698 cert706 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert68 cert558 cert74 (@xarg1) (@xarg2) cert560 cert563 cert701 cert707
        cert698 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert558
        cert68 (@xarg1) (@xarg2) cert559 cert707 cert701 (@Schanuel.Circuit.Wires.run_right (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert68 cert701)) (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert68 cert50 cert32 cert50 (@xarg1) (@xarg2) cert562
        cert87 cert701 cert339 cert697 cert339 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@Y) cert51 (@Y) (@Q) (@xarg1) (@xarg2) cert26 cert561 (((@xarg4)).1).2
        cert340 (((@xarg4)).1).2 (((@xarg4)).2).1 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Y) (((@xarg4)).1).2) (@Schanuel.Circuit.Wires.run_right
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Q) (((@xarg4)).2).1)) cert376))))
        (@_root_.Eq.symm (@xarg1 cert75) cert700 cert699 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert67 cert75 (@xarg1) (@xarg2) cert133 cert446 cert689 cert689
        cert699 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 cert51
        cert17 cert51 (@xarg1) (@xarg2) cert132 cert60 cert688 cert340 cert688 cert340 (@Schanuel.Circuit.Wires.run_id
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 cert688) cert393)
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert71 cert75
        (@xarg1) (@xarg2) cert118 cert445 cert689 cert720 cert699 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert75 cert71 (@xarg1) (@xarg2) cert109 cert117 cert689 cert699
        cert720 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert75
        cert75 (@xarg1) (@xarg2) cert106 cert108 cert689 cert699 cert699 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert76 cert75 (@xarg1) (@xarg2) cert104 cert105
        cert689 cert722 cert699 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert67 cert77 cert76 (@xarg1) (@xarg2) cert101 cert103 cert689 cert724 cert722
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert79 cert77
        (@xarg1) (@xarg2) cert96 cert100 cert689 cert726 cert724 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert79 cert79 (@xarg1) (@xarg2) cert92 cert95 cert689 cert726 cert726
        (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert67 cert79
        (@xarg1) (@xarg2) cert80 cert91 cert689 cert689 cert726 cert703 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert67 cert77 cert79 (@xarg1) (@xarg2) cert82 cert90
        cert689 cert724 cert726 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert77 cert67 (@xarg1) (@xarg2) cert81 cert724 cert689 (@Schanuel.Circuit.Wires.run_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@Q) cert50 cert688
        (((@xarg4)).2).1 cert339)) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert77 cert84 cert79 (@xarg1) (@xarg2) cert88 cert89 cert724 cert730 cert726
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert50 cert83
        cert50 (@xarg1) (@xarg2) cert86 cert87 cert723 cert339 cert729 cert339 (@Schanuel.Circuit.Wires.run_swap (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@Q) cert688 (((@xarg4)).2).1)
        cert376) cert733))) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@Q) cert78 (@Q) cert78 (@xarg1) (@xarg2) cert93 cert94 (((@xarg4)).2).1 cert725 (((@xarg4)).2).1 cert725
        (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Q) (@Q) (@xarg1)
        (@xarg2) cert30 (((@xarg4)).2).1 (((@xarg4)).2).1 cert382) (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert78 cert725))) (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert79 cert84 cert77 (@xarg1) (@xarg2) cert97 cert99
        cert726 cert730 cert724 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert84 cert79 (@xarg1) (@xarg2) cert89 cert730 cert726 cert733) (@Schanuel.Circuit.Checks.ev_par (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert83 cert50 cert34 cert50 (@xarg1) (@xarg2) cert98 cert87
        cert729 cert339 cert723 cert339 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@Q) cert17 (((@xarg4)).2).1 cert688) cert376)))
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert50 cert33
        cert50 (@xarg1) (@xarg2) cert102 cert87 cert723 cert339 cert721 cert339 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33 cert34 (@xarg1) (@xarg2) cert37 cert721 cert723
        (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert33
        (@xarg1) (@xarg2) cert36 cert723 cert721 (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X) (@Y) (@Q) (((@xarg4)).1).1 (((@xarg4)).1).2
        (((@xarg4)).2).1))) cert376)) cert751) (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@X) cert74 (@X) cert74 (@xarg1) (@xarg2) cert41 cert107 (((@xarg4)).1).1
        cert698 (((@xarg4)).1).1 cert698 cert706 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert74 cert698))) (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert75 cert76 cert71 (@xarg1) (@xarg2) cert110 cert116
        cert699 cert722 cert720 (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert76 cert75 (@xarg1) (@xarg2) cert105 cert722 cert699 cert751) (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert76 cert112 cert71 (@xarg1) (@xarg2) cert114 cert115
        cert722 cert758 cert720 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert33 cert50 cert111 cert50 (@xarg1) (@xarg2) cert113 cert87 cert721 cert339 cert757 cert339
        (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@X) cert32 (((@xarg4)).1).1 cert697) cert376) cert761))) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert71 cert71 cert75 (@xarg1) (@xarg2) cert442 cert444 cert720 cert720
        cert699 (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32 cert70
        cert32 cert70 (@xarg1) (@xarg2) cert441 cert120 cert697 cert719 cert697 cert719 (@Schanuel.Circuit.Wires.run_id
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert32 cert697)
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert70 cert719)) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert71 cert112 cert75 (@xarg1) (@xarg2) cert124 cert443 cert720 cert758 cert699 (@Schanuel.Circuit.Checks.ev_inv
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert112 cert71 (@xarg1) (@xarg2) cert115 cert758
        cert720 cert761) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert112 cert76 cert75 (@xarg1) (@xarg2) cert126 cert105 cert758 cert722 cert699 (@Schanuel.Circuit.Checks.ev_par
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert111 cert50 cert33 cert50 (@xarg1) (@xarg2) cert125
        cert87 cert757 cert339 cert721 cert339 (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert32 (@X) cert697 (((@xarg4)).1).1) cert376)
        cert751)))))))))));
      cert781);
      let cert784 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert52 cert64 cert58);
      let cert785 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert62 cert167);
      let cert786 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert52
        cert9 cert52 cert63 cert58);
      let cert800 := (@_root_.Eq.refl cert66 cert64);
      let cert802 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert75 cert69 cert444 cert453);
      let cert803 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert71 cert69 cert442 cert802);
      let cert819 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert462 := (@_root_.Prod (@xarg1 (@Y)) (@xarg1 (@Q)));
      let cert464 := (@_root_.Prod (@xarg1 (@X)) (@_root_.PUnit));
      let cert465 := (@_root_.Prod cert462 cert464);
      let cert476 := (@fun (xarg4 : (@xarg1 (@Y))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert479 := (@fun (xarg4 : (@xarg1 (@X))) => (@xarg4));
      let cert818 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      let cert471 := (@fun (xarg4 : cert465) => let cert468 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y) (@Q) (((@xarg4)).1).1 (((@xarg4)).1).2);
      let cert469 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert50 (((@xarg4)).2).1 cert339);
      let cert470 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert70 cert468 cert469);
      cert470);
      let cert350 := (@fun (xarg4 : (@_root_.PUnit)) => cert339);
      let cert376 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert50 cert339);
      (@fun (xarg3 : cert322) => let cert477 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@Y));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      let cert480 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@X));
      let cert353 := (@Schanuel.Circuit.Checks.richVac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3));
      let cert482 := (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70 (@xarg1) (@xarg2) (@xarg3) cert462 cert464 (@fun (xarg4 : cert462) => (@Schanuel.Circuit.Wiring.pack (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y) (@Q) ((@xarg4)).1 ((@xarg4)).2))
        (@fun (xarg4 : cert464) => let cert474 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@X) cert50 ((@xarg4)).1 cert339);
      cert474) (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Y) (@Q)
        (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Y)) (@xarg1 (@Q)) cert476 cert349 cert477 cert351)
        (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X) cert50
        (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@X)) (@_root_.PUnit) cert479 cert350 cert480 cert353));
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert69 (@xarg1)
        (@xarg2) (@xarg3) cert465 cert471 cert137 cert803 cert482 (@fun (xarg4 : cert465) => let cert468 :=
        (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Y)
        (@Q) (((@xarg4)).1).1 (((@xarg4)).1).2);
      let cert469 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert50 (((@xarg4)).2).1 cert339);
      let cert470 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert70 cert468 cert469);
      let cert486 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 (((@xarg4)).1).2 cert339);
      let cert520 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Y) cert51 (((@xarg4)).1).1 cert486);
      let cert521 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert68 (((@xarg4)).2).1 cert520);
      let cert806 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert71 cert69 cert803 cert470);
      let cert485 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) (@Y) (((@xarg4)).2).1 (((@xarg4)).1).1);
      let cert487 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 cert51 cert485 cert486);
      let cert489 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert17 (@Q) cert485 (((@xarg4)).1).2);
      let cert490 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert34 cert50 cert489 cert339);
      let cert491 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert32 (((@xarg4)).2).1 cert468);
      let cert492 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert33 cert50 cert491 cert339);
      let cert494 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 (@X) cert468 (((@xarg4)).2).1);
      let cert495 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert111 cert50 cert494 cert339);
      let cert497 := (@Schanuel.Circuit.Checks.ev_inv (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert112
        cert71 (@xarg1) (@xarg2) cert115 cert495 cert470 (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert32 (@X) cert50 cert468 (((@xarg4)).2).1 cert339));
      let cert499 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert111
        cert50 cert33 cert50 (@xarg1) (@xarg2) cert125 cert87 cert494 cert339 cert491 cert339
        (@Schanuel.Circuit.Wires.run_swap (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert32 (@X) cert468 (((@xarg4)).2).1) cert376);
      let cert507 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert77 cert67 (@xarg1) (@xarg2) cert130 cert81 cert470 cert490 cert487 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert76 cert77 (@xarg1) (@xarg2) cert128 cert129
        cert470 cert492 cert490 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert71 cert71 cert76 (@xarg1) (@xarg2) cert123 cert127 cert470 cert470 cert492
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert71 cert470) (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert71 cert112 cert76 (@xarg1) (@xarg2) cert124 cert126 cert470 cert495 cert492 cert497 cert499))
        (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33 cert50 cert34
        cert50 (@xarg1) (@xarg2) cert37 cert87 cert491 cert339 cert489 cert339 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert34 cert33 (@xarg1) (@xarg2) cert36 cert489 cert491
        (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        (@X) (@Y) (@Q) (((@xarg4)).2).1 (((@xarg4)).1).1 (((@xarg4)).1).2)) cert376)) (@Schanuel.Circuit.Wires.run_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@Q) cert50 cert485
        (((@xarg4)).1).2 cert339));
      let cert509 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) cert51 cert486);
      let cert510 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17
        cert51 cert17 cert51 (@xarg1) (@xarg2) cert132 cert60 cert485 cert486 cert485 cert486
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert17 cert485) cert509);
      let cert528 := (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@X) (@Y) cert51 (((@xarg4)).2).1 (((@xarg4)).1).1 cert486);
      let cert514 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert32
        cert70 cert32 cert70 (@xarg1) (@xarg2) cert441 cert120 cert468 cert469 cert468 cert469
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert32 cert468) (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) cert70 cert469));
      let cert515 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert32 cert50 cert468 cert339);
      let cert516 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@X) cert74 (((@xarg4)).2).1 cert515);
      let cert519 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71
        cert112 cert75 (@xarg1) (@xarg2) cert124 cert443 cert470 cert495 cert516 cert497 (@Schanuel.Circuit.Checks.ev_seq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert112 cert76 cert75 (@xarg1) (@xarg2) cert126
        cert105 cert495 cert492 cert516 cert499 (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X) cert32 cert50 (((@xarg4)).2).1 cert468 cert339)));
      let cert524 := (@Schanuel.Circuit.Checks.ev_par (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X)
        cert74 (@X) cert68 (@xarg1) (@xarg2) cert41 cert452 (((@xarg4)).2).1 cert515 (((@xarg4)).2).1 cert520
        (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@X)
        (((@xarg4)).2).1) (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Y) (@Q) cert50 (((@xarg4)).1).1 (((@xarg4)).1).2 cert339));
      (@_root_.Eq.trans (@xarg1 cert69) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert71 cert69 cert137 cert470) cert521 cert806 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert67 cert69 (@xarg1) (@xarg2) cert131 cert136
        cert470 cert487 cert521 cert507 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert67 cert67 cert69 (@xarg1) (@xarg2) cert133 cert135 cert487 cert487
        cert521 cert510 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert67 cert67 cert69 (@xarg1) (@xarg2) cert80 cert134 cert487 cert487 cert521 (@Schanuel.Circuit.Wires.run_id
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert67 cert487) cert528)))
        (@_root_.Eq.symm (@xarg1 cert69) cert806 cert521 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert71 cert71 cert69 (@xarg1) (@xarg2) cert442 cert802 cert470 cert470
        cert521 cert514 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert71 cert75 cert69 (@xarg1) (@xarg2) cert444 cert453 cert470 cert516 cert521 cert519 cert524))))))));
      cert818);
      let cert829 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert67 cert122 cert131);
      let cert830 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert52 cert829 cert163);
      let cert831 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert830 cert200);
      let cert832 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert67 cert831 cert72);
      let cert833 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert69 cert832 cert135);
      let cert834 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert69 cert833 cert140);
      let cert835 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert67 cert834 cert161);
      let cert836 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert52 cert835 cert163);
      let cert837 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert9 cert836 cert185);
      let cert838 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert9 cert210 cert31);
      let cert840 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert53 cert836 cert184);
      let cert841 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert53 cert830 cert184);
      let cert842 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert76 cert73 cert104);
      let cert843 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert77 cert73 cert101);
      let cert852 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert76 cert122 cert128);
      let cert855 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert71 cert122 cert123);
      let cert863 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert71 cert77 cert122 cert130);
      let cert865 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert830 cert167);
      let cert878 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 cert836 cert167);
      let cert882 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert67 cert832 cert80);
      let cert885 := (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert69 cert69 cert834 cert144);
      let cert946 := (@fun (xarg1 : cert316) => let cert319 := (@Schanuel.Circuit.Wires (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1));
      let cert921 := (@_root_.Prod (@xarg1 (@Z)) (@xarg1 (@Q)));
      let cert344 := (@fun (xarg4 : (@xarg1 (@Z))) => (@xarg4));
      let cert349 := (@fun (xarg4 : (@xarg1 (@Q))) => (@xarg4));
      let cert945 := (@fun (xarg2 : cert319) => let cert322 := (@Schanuel.Circuit.Token (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2));
      let cert334 := (@Schanuel.Circuit.Wires.toWiring (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2));
      let cert339 := (@Schanuel.Circuit.Wiring.vac (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334);
      (@fun (xarg3 : cert322) => let cert348 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@Z));
      let cert351 := (@Schanuel.Circuit.Checks.richLeaf (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@xarg3) (@Q));
      (@Schanuel.Circuit.Checks.richRun (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 (@xarg1)
        (@xarg2) (@xarg3) cert921 (@fun (xarg4 : cert921) => let cert922 := (@Schanuel.Circuit.Wiring.pack (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Z) (@Q) ((@xarg4)).1 ((@xarg4)).2);
      cert922) cert64 cert420 (@Schanuel.Circuit.Checks.richPair (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@Z) (@Q) (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@Z)) (@xarg1 (@Q)) cert344 cert349 cert348 cert351) (@fun
        (xarg4 : cert921) => let cert922 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) cert334 (@Z) (@Q) ((@xarg4)).1 ((@xarg4)).2);
      let cert926 := (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert9 cert9 cert420 cert922);
      let cert927 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Q) cert50 ((@xarg4)).2 cert339);
      let cert928 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 (@Z) cert51 ((@xarg4)).1 cert927);
      let cert929 := (@Schanuel.Circuit.Wiring.pack (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        cert334 cert9 cert50 cert922 cert339);
      let cert933 := (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert53 cert52 (@xarg1) (@xarg2) cert56 cert57 cert922 cert929 cert928 (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert53 cert9 (@xarg1) (@xarg2) cert55 cert929 cert922
        (@Schanuel.Circuit.Wires.run_right (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2)
        cert9 cert922)) (@Schanuel.Circuit.Wires.run_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@xarg1) (@xarg2) (@Z) (@Q) cert50 ((@xarg4)).1 ((@xarg4)).2 cert339));
      let cert392 := (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@xarg1)
        (@xarg2) (@Z) ((@xarg4)).1);
      (@_root_.Eq.trans (@xarg1 cert9) (@Schanuel.Circuit.Wiring.run (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) (@xarg1) cert334 cert9 cert9 cert64 cert922) cert922 cert926 (@Schanuel.Circuit.Checks.ev_seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert9 (@xarg1) (@xarg2) cert62 cert63 cert922
        cert928 cert922 (@Schanuel.Circuit.Checks.ev_seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert52 (@xarg1) (@xarg2) cert58 cert61 cert922 cert928 cert928 cert933 (@Schanuel.Circuit.Checks.ev_par
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z) cert51 (@Z) cert51 (@xarg1) (@xarg2) cert59
        cert60 ((@xarg4)).1 cert927 ((@xarg4)).1 cert927 cert392 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert51 cert927))) (@Schanuel.Circuit.Checks.ev_inv (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 (@xarg1) (@xarg2) cert58 cert922 cert928
        cert933)) (@_root_.Eq.symm (@xarg1 cert9) cert926 cert922 (@Schanuel.Circuit.Wires.run_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert922)))))));
      cert945);
      (@Schanuel.Circuit.Checks.finished_gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert47
        cert48 cert64 (@_root_.Eq.trans cert66 cert47 cert187 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert9 cert64 cert48) (@_root_.Eq.trans cert66 cert47 cert197
        cert187 (@_root_.Eq.trans cert66 cert47 cert207 cert197 (@_root_.Eq.trans cert66 cert47 cert211 cert207
        (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert9
        cert31 cert31 cert46 cert210 cert214 cert228) (@Schanuel.Circuit.Checks.sewn (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert211 cert231 cert207 (@Schanuel.Circuit.Checks.sewseq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert9 cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert56 cert31 cert210
        cert233 cert231 (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        (@Z) (@Q) (@Q) cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert56 cert29 cert30 cert58 cert235 (@Schanuel.Circuit.GateSystem.seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert199 cert176)
        (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166
        cert199 cert179) cert233 cert239 (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@Z) cert17 (@Z) cert9 cert51 (inferInstanceAs (@Schanuel.Circuit.Coherent
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert58 cert22 cert28 cert240 cert235 cert245
        (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 cert17 (@Z)
        cert9 cert51 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert240 cert27 (@p) cert198 cert235 (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@X) (@X) (@Y) (@Y) cert9 cert51 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert240 (@b) cert26
        cert189 cert246 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert69 cert143 cert190 cert153) (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert143 cert190 cert156) cert198 (@Schanuel.Circuit.seq_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert67 cert69 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert80 cert134)
        (@_root_.Eq.symm cert251 cert246 cert190 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert190)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert69 cert143 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert190 cert144 cert152)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert143
        cert143 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert190 cert153 cert155) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert69 cert143 cert67 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert190 cert156 cert160)) (@_root_.Eq.symm cert238 cert235 cert199
        (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert199)))) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52
        cert52 cert166 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert199 cert167 cert175) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert166 (inferInstanceAs (@Schanuel.Circuit.Coherent
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert199 cert176 cert178)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166
        cert53 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert199 cert179 cert183)) (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert9 cert33 cert9 cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert233 cert209 cert45 cert266 cert231 (@Schanuel.Circuit.Checks.sewseq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert34 cert33 cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert233 cert208 cert102
        cert267 cert266 (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z)
        cert17 (@Q) (@Q) cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert233 cert22 cert93 cert201 cert268 (@Schanuel.Circuit.GateSystem.seq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert79 cert202 cert92)
        (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert79
        cert202 cert96) cert267 (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert52 cert53 cert52 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert199 cert184 cert57) (@_root_.Eq.symm cert242 cert268 cert202
        (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert202)) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67
        cert67 cert79 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert202 cert80 cert91) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert9 cert67 cert79 cert79 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert202 cert92 cert95) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert79 cert77 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert202 cert96 cert100)) (@Schanuel.Circuit.seq_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert77 cert76 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert202 cert101
        cert103)) (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert33 cert9 cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert266 cert44 cert39 cert280 cert231 (@Schanuel.Circuit.Checks.sewpar
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@X) (@X) cert32 cert32 cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert266 cert41 (@c)
        (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert75
        cert202 cert106) (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert67 cert75 cert202 cert109) cert203 cert283 cert280 (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert76 cert75 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert202 cert104 cert105) (@Schanuel.Circuit.seq_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert75 cert75 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert202 cert106 cert108)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert75
        cert71 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert202 cert109 cert117) (@_root_.Eq.symm cert287 cert283 cert204 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert204)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert71 cert76 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert204 cert123
        cert127)) (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert34 cert9 cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert280 cert37 cert38 cert292 cert231 (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert76 cert77 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert204 cert128 cert129)
        (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 (@Z) (@Q) (@Q)
        cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert292 (@p) cert30 cert205 cert294 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert206 cert176) (@Schanuel.Circuit.GateSystem.seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert206 cert179) cert231
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert77
        cert67 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert204 cert130 cert81) (@_root_.Eq.symm cert238 cert294 cert206 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert206)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert52 cert166 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert206 cert167 cert175)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166
        cert166 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert206 cert176 cert178) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert52 cert166 cert53 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert206 cert179 cert183)))))) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert53 cert9 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert206 cert184
        cert55))) (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert52 cert9 cert206 cert196 cert185 cert185 (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert52 cert205 cert195 cert163 cert163
        (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert67
        cert204 cert194 cert131 cert131 (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert71 cert203 cert193 cert121 cert121
        (@Schanuel.Circuit.Checks.cancelStep (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 (@Z)
        cert51 cert51 cert9 cert71 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert198 (@p) cert200 cert22 cert118 cert60 cert193 cert313 cert402
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert67
        cert71 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert190 cert161 cert191)) (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert71 cert71) cert121)) (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert71 cert67) cert131)) cert412) cert415))
        (@Schanuel.Circuit.Checks.abraid (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert9
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert197
        cert186 cert64 (@Schanuel.Circuit.Checks.compare (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert17 (@Z) cert51 cert51 cert9 cert9 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert9 cert9 cert195 cert162 (@p) cert185 cert185 cert64 cert60 cert420
        (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert52 cert9 cert421
        cert422 cert438) (@_root_.Eq.trans cert242 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert67 cert195 cert133) (@Schanuel.Circuit.GateSystem.seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert67 cert64 cert456)
        (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert67
        cert64 cert162) (@Schanuel.Circuit.Checks.compare (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert32 cert32 cert70 cert70 cert9 cert9 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert67 cert67 cert193 cert450 (@c) cert131 cert455 cert64 cert120 cert133
        (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert71 cert67 cert459
        cert460 cert556) (@Schanuel.Circuit.Checks.compare (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@X) (@X) cert68 cert74 cert9 cert9 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert71 cert71 cert189 cert447 (@b) cert192 cert117 cert64 cert564 cert442
        (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert69 cert71 cert565
        cert567 cert682) (@Schanuel.Circuit.Checks.compare (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        (@Z) cert17 cert51 cert51 cert9 cert9 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert69 cert75 cert58 cert58 cert22 cert135 cert446 cert64 cert60 cert566
        (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert67 cert75 cert684
        cert685 cert782) (@_root_.Eq.symm cert238 cert784 cert62 (@_root_.Eq.trans cert238 cert784 cert785 cert62
        (@_root_.Eq.trans cert238 cert784 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert52 cert62 cert786) cert785 (@Schanuel.Circuit.seq_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert9 cert52 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert62 cert63 cert58)
        (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert52
        cert62 cert62 cert786 cert167 (@_root_.Eq.refl cert238 cert62) (@Schanuel.Circuit.inv_seq_self (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 (inferInstanceAs (@Schanuel.Circuit.Coherent
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert58))) (@Schanuel.Circuit.seq_id (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 (inferInstanceAs (@Schanuel.Circuit.Coherent
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert62)))))) (@Schanuel.Circuit.Checks.seqcongr (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert67 cert64 cert64 cert456 cert162 cert800
        (@_root_.Eq.symm cert242 cert162 cert456 (@Schanuel.Circuit.Checks.swapStep (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert32 cert32 (@X) (@X) cert70 cert68 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert50 cert9 cert67
        cert119 (@c) cert137 (@b) cert161 cert120 cert452 cert447 (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert71 cert69 cert137 cert803 cert819) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert71 cert75 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert118
        cert445)))))))) (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert9 cert9 cert64 cert64 cert186 cert48 cert800 (@_root_.Eq.symm cert66 cert48 cert186 (@_root_.Eq.trans
        cert66 cert48 cert837 cert186 (@_root_.Eq.trans cert66 cert48 cert838 cert837 (@Schanuel.Circuit.Checks.seqcongr
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9 cert9 cert46 cert210 cert31 cert31 cert228
        cert214) (@Schanuel.Circuit.Checks.sewn (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert9
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert838
        cert840 cert837 (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert9 cert9 cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert56 cert210 cert31 cert841 cert840 (@Schanuel.Circuit.Checks.sewseq
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert33 cert9 cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert56 cert209 cert45
        cert842 cert841 (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert34 cert33 cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert56 cert208 cert102 cert843 cert842 (@Schanuel.Circuit.Checks.sewpar
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z) cert17 (@Q) (@Q) cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert56 cert22 cert93
        cert58 cert240 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9
        cert67 cert79 cert73 cert92) (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert79 cert73 cert96) cert843 cert239 cert245
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert67
        cert79 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert73 cert80 cert91) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert67 cert79 cert79 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert92 cert95) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert79 cert77 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert96 cert100)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert77 cert76 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert101 cert103))
        (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33 cert33 cert9
        cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert842 cert44 cert39 cert852 cert841 (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@X) (@X) cert32 cert32 cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert842 cert41 (@c)
        (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert75
        cert73 cert106) (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert67 cert75 cert73 cert109) cert119 cert855 cert852 (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert76 cert75 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert104 cert105) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert75 cert75 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert73 cert106 cert108)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert75
        cert71 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert73 cert109 cert117) (@_root_.Eq.symm cert287 cert855 cert122 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert122)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert71 cert76 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert122 cert123
        cert127)) (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert33
        cert34 cert9 cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert852 cert37 cert38 cert863 cert841 (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert76 cert77 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert122 cert128 cert129)
        (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 (@Z) (@Q) (@Q)
        cert9 cert50 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert863 (@p) cert30 cert829 cert865 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert830 cert176) (@Schanuel.Circuit.GateSystem.seq (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert830 cert179) cert841
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert77
        cert67 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert122 cert130 cert81) (@_root_.Eq.symm cert238 cert865 cert830 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert830)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert52 cert166 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert830 cert167 cert175)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166
        cert166 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert830 cert176 cert178) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert52 cert166 cert53 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert830 cert179 cert183))))) (@Schanuel.Circuit.Checks.sewpar (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z) (@Z) (@Q) (@Q) cert9 cert50 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert841 cert29 cert30
        cert831 cert878 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert52 cert166 cert836 cert176) (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert836 cert179) cert840 (@Schanuel.Circuit.seq_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert53 cert52 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert830 cert184 cert57)
        (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) (@Z) cert17 (@Z)
        cert9 cert51 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert831 cert22 cert28 cert882 cert878 (@_root_.Eq.symm cert242 cert882 cert832 (@Schanuel.Circuit.seq_id
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert832))
        (@Schanuel.Circuit.Checks.sewseq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert17 cert17 (@Z)
        cert9 cert51 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert882 cert27 (@p) cert835 cert878 (@Schanuel.Circuit.Checks.sewpar (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (@X) (@X) (@Y) (@Y) cert9 cert51 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert882 (@b) cert26
        cert833 cert885 (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert69 cert143 cert834 cert153) (@Schanuel.Circuit.GateSystem.seq (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert143 cert834 cert156) cert835 (@Schanuel.Circuit.seq_assoc
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert67 cert69 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert832 cert80 cert134)
        (@_root_.Eq.symm cert251 cert885 cert834 (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert834)) (@Schanuel.Circuit.seq_assoc (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert69 cert143 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert834 cert144 cert152)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert143
        cert143 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert834 cert153 cert155) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))
        cert9 cert69 cert143 cert67 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert834 cert156 cert160)) (@_root_.Eq.symm cert238 cert878 cert836
        (@Schanuel.Circuit.seq_id (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52
        (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert836)))) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52
        cert52 cert166 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))))) cert836 cert167 cert175) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166 cert166 (inferInstanceAs (@Schanuel.Circuit.Coherent
        (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert836 cert176 cert178)
        (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert166
        cert53 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R)))))
        cert836 cert179 cert183))) (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert9 cert52 cert53 cert9 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert836 cert184 cert55))) (@Schanuel.Circuit.Checks.seqcongr (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert52 cert9 cert836 cert164 cert185 cert185
        (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert67 cert52
        cert835 cert162 cert163 cert163 (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert67 cert834 cert141 cert161 cert161
        (@Schanuel.Circuit.Checks.seqcongr (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert9 cert69 cert69
        cert833 cert138 cert140 cert140 (@Schanuel.Circuit.Checks.cancelStep (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert17 (@Z) cert51 cert51 cert9 cert69 (inferInstanceAs
        (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert829 (@p) cert200
        cert22 cert135 cert60 cert138 cert313 cert402 (@Schanuel.Circuit.seq_assoc (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) cert9 cert71 cert67 cert69 (inferInstanceAs (@Schanuel.Circuit.Coherent (@R)
        (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))))) cert122 cert131 cert136)) (@_root_.Eq.refl
        (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem (@R))) cert69 cert69)
        cert140)) (@_root_.Eq.refl (@Schanuel.Circuit.GateSystem.Gate (@R) (inferInstanceAs (@Schanuel.Circuit.GateSystem
        (@R))) cert69 cert67) cert161)) cert412) cert415))))) (@Schanuel.Circuit.Coherent.ext (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))) (inferInstanceAs (@Schanuel.Circuit.Coherent (@R) (inferInstanceAs
        (@Schanuel.Circuit.GateSystem (@R))))) cert9 cert9 cert64 cert420 cert946)))

lemma invoice_flick (b : D.P.block X ⇝ D.P.block X)
    (x : D.E (D.P.block (X × Y))) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (invG (D.P.zip X Y) ⨟ b ⨷ idG ⨟ D.P.zip X Y) x) t (fun p => g p.2) =
      D.invoice x t (fun p => g p.2) := by
  apply congrArg (· * D.amp)
  apply Pattern.Intertwines.bill (frame_comm _ b _ _ (D.P.gate_outer D.te X g))
  rw [imageOf, imageOf, run_par, run_id]

lemma wMap_snoc {R : Type*} [GateSystem R] {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
    [IsometricGates X] [∀ A, WSpace (X A)] [PreservesInterpolation X] {A B : R} (y : X B) :
    WMap (fun x : X A => x ⊠ y) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ y) v h

section Caddy

variable (R : Type) [Alphabet R]

def caddy (x : D.Rack X Q) (t : ℝ) : D.Rack X (Q × R) :=
  run (assocG ⨟ idG ⨷ D.P.zip Q R) (x ⊠ D.P.ghz D.E R t t)

omit [Fintype Q] [DecidableEq Q] in
lemma isometry_caddy (t : ℝ) :
    Isometry (fun x : D.Rack X Q => D.caddy R x t) :=
  (isometry_run _).comp (isometry_pack_right _)

omit [Fintype Q] [DecidableEq Q] in
lemma dist_caddy_sq (x y : D.Rack X Q) (u t : ℝ) :
    (dist (D.caddy R x u) (D.caddy R y t) * D.amp) ^ 2 =
      (dist x y * D.amp) ^ 2 + 2 * (u-t)^2 * width R := by
  rw [caddy,caddy,dist_run,mul_pow,mul_pow,amp_sq,sq_pack,add_mul,
    D.P.dist_ghz_sq D.E R le_rfl le_rfl]
  ring

omit [Fintype Q] [DecidableEq Q] in
lemma wMap_caddy (t : ℝ) :
    WMap (fun x : D.Rack X Q => D.caddy R x t) :=
  (PreservesInterpolation.wMap_run _).comp (wMap_snoc _)

lemma caddy_imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) :
    D.caddy R (D.imageOf Q x t) t = D.imageOf (Q × R) x t := by
  rw [caddy,imageOf,imageOf,run_seq,run_assoc,run_par,run_id,D.P.ghz_prod _ _ _ le_rfl]

variable [Fintype R] [DecidableEq R]

lemma caddy_run (x : D.Rack X Q) (t : ℝ) (g : X → ComplexGL Q) :
    D.caddy R (run (D.gate g) x) t =
      run (D.gate (fun p => (g p).kronecker 1)) (D.caddy R x t) := by
  unfold gate caddy
  rw [(D.P.gate_post D.te R g).act, run_par, run_id]

end Caddy

lemma charge_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : D.E (D.P.block X)) (u t : ℝ) (g : X → ComplexGL R) :
    let b := D.caddy R (D.imageOf Q x u) t
    dist (run (D.gate (fun p => (1 : ComplexGL Q).kronecker (g p))) b) b * D.amp =
      D.invoice x t g := by
  dsimp only [invoice,gate,imageOf,caddy]
  rw [(D.P.gate_pre D.te Q g).bill (x := D.imageOf R x t ⊠ D.P.ghz D.E Q u u),
    run_par, run_id, dist_pack_right, imageOf]
  rw [imageOf, run_seq, run_assoc, run_par, run_seq, run_assoc, run_par, run_seq, run_swap]

lemma charge_flame
    (x : D.E (D.P.block X))
    {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    let g := additive h (Real.exp (-a * D.P.k))
    let b := D.caddy (Fin 2) (D.imageOf Quart x u) t
    dist (run (D.gate (fun _ => g)) b) b * D.amp ≤ D.C * Real.exp (-a / D.C) := by
  intro h g b
  have hg : g.val.det = 1 := Matrix.det_transvection_of_ne _ _ h _
  obtain ⟨d,hd,hg⟩ := D.P.gate_stereo D.te X g hg
  unfold b caddy imageOf gate
  rw [run_seq, run_assoc, hg.act, dist_run, run_par, run_id, dist_pack_left]
  exact D.flame.bound D.te D.P hu ht ha hp hi d hd

section Origin

lemma phaseInvariant (X Q : Type) [Alphabet X] [Alphabet Q] {s t : ℝ} (h : s ≤ t) :
    MatrixIso.PhaseInvariant (D.imageOf Q (D.P.ghz D.E X s t) t) := by
  intro f hf
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [MatrixIso.mat_phase]
    exact mul_eq_one_comm.mp (MatrixIso.phase_rot _ f hf i)
  · intro i p q h
    rw [MatrixIso.mat_phase]
    exact Matrix.diagonal_apply_ne _ (fun e => h (congrArg Prod.fst e))

lemma gate_uni {s t : ℝ} (h : s ≤ t) {g : X → ComplexGL Q} (hg : ∀ p, Uni (g p)) :
    run (D.gate g) (D.imageOf Q (D.P.ghz D.E X s t) t) =
      D.imageOf Q (D.P.ghz D.E X s t) t := by
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [gate,D.P.gateIso_mat]
    exact (D.P.gateMatrix_uni g hg i).1
  · intro i p q h
    rw [gate,D.P.gateIso_mat,D.P.gateMatrix_apply,ite_eq_right h]

lemma run_gate_mul (g h : X → ComplexGL Q) (x : D.Rack X Q) :
    run (D.gate (g*h)) x = run (D.gate g) (run (D.gate h) x) := by
  rw [gate,D.P.gateIso_mul,run_seq,gate,gate]

lemma invoice_wave [Fintype X] {s t : ℝ} (h : s ≤ t) (d : X → Q → ℂ) :
    D.invoice (D.P.ghz D.E X s t) t (fun p => wave (d p)) ^ 2 =
      driftSq D.P.k (fun p q => (d p q).re) := by
  let f p q := (d p q).re
  let u p := wave (fun q => d p q - f p q)
  have hu (p) : Uni (u p) := Uni.wave (by intro q; simp [f])
  have e : (fun p => wave (d p)) = (fun p => wave (fun q => f p q)) * u := by
    funext p
    rw [Pi.mul_apply]
    unfold u
    rw [← wave_add]
    congr 1
    funext q
    simp
  rw [e,invoice,run_gate_mul,D.gate_uni h hu,gate,D.P.gateIso_dial,mul_pow,amp_sq,dist_comm]
  rw [← D.P.drift_eq f]
  congr 1
  exact tendsto_nhds_unique
    (D.dial (D.phaseInvariant X Q h) _ (D.P.gateScore_fourth_bdd D.te f))
    (D.P.gateScore_second D.te f)

lemma invoice_bound (g : X → ComplexGL Q) :
    ∃ C, ∀ {s t : ℝ}, s ≤ t → D.invoice (D.P.ghz D.E X s t) t g ≤ C := by
  let := Fintype.ofFinite X
  let u p := stageLeft (g p)
  let v p := stageRight (g p)
  let f p q := (pitch (g p) q : ℂ)
  let a p := wave (f p)
  refine ⟨√(driftSq D.P.k (fun p q => (f p q).re)), ?_⟩
  intro s t h
  apply Real.le_sqrt_of_sq_le
  apply le_of_eq
  rw [← D.invoice_wave h f]
  congr 1
  have hu (p) : Uni (u p) := uni_stageLeft _
  have hv (p) : Uni (v p) := uni_stageRight _
  conv_lhs => rw [show g = u * a * v from funext fun p => svd _]
  rw [invoice,run_gate_mul,D.gate_uni h hv,run_gate_mul]
  conv_rhs =>
    rw [invoice, ← dist_run (D.gate u)]
    rw [D.gate_uni h hu]

end Origin

end MatrixAction.Construction
end OAI.NumberTheory.Transcendence.Schanuel
