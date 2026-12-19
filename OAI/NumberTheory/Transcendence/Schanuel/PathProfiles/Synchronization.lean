module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.SiteStates
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Travel
public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Comparison
import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Measurement
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.RecordBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Synchronization of site measurements

Combine simultaneous representatives with the return estimates to obtain a family
of states that satisfies the calibration conditions along the path.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Circuit CAT Presentation Calibration Pairing Swap Leakage Growth Holonomy PathTransport MovingFlags Specialization
open Filter Topology
open scoped PathTransport.Speed Alphabet

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}
  {Br : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}

section
/-! ## Recording objects

`AsymptoticImage`: state families representing a measured object up to
vanishing error in distance, with user-chosen label identification.
-/

variable [StateSpace.Facts] [Recenter.Laws] (T : Relay f E Br A) (s : p.P)
  {U V : ∀ i, ThermalReg (p.sky (f.n i))}
  {X Y : f.I → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

def AsymptoticImage (g : ∀ i, (p.pattern (f.n i)).block (X i) ⇝ U i)
    (a : LimitState ((f.venue A).batch s) X) (x : ∀ i, StateLimit (E i s) (U i)) : Prop :=
  ∃ r : StateFamily ((f.venue A).batch s) X, StateFamily.Caps 0 1 r ∧ r.Represents a ∧
    Tendsto (fun i => dist (x i) (run (g i) ((T i s).record (r i)))) f.V (𝓝 0)

variable {T s}
variable {g : ∀ i, (p.pattern (f.n i)).block (X i) ⇝ U i}
  {h : ∀ i, (p.pattern (f.n i)).block (Y i) ⇝ V i}
  {a : LimitState ((f.venue A).batch s) X} {b : LimitState ((f.venue A).batch s) Y}
  {x : ∀ i, StateLimit (E i s) (U i)} {y : ∀ i, StateLimit (E i s) (V i)}

lemma AsymptoticImage.pack (hx : AsymptoticImage T s g a x) (hy : AsymptoticImage T s h b y) :
    AsymptoticImage T s (fun i => invG ((p.pattern (f.n i)).zip (X i) (Y i)) ⨟ g i ⨷ h i)
      (a.pack b) (fun i => x i ⊠ y i) := by
  obtain ⟨r,rc,ra,d⟩ := hx
  obtain ⟨u,uc,ub,d'⟩ := hy
  refine ⟨_,rc.pack uc,ra.pack ub,?_⟩
  have ht := d.add d'
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [rc,uc] with i p q
  rw [StateFamily.pack, (T i s).record_pack p q, run_seq, run_inv, run_par]
  exact dist_pack_le (x i) _ (y i) _

lemma AsymptoticImage.close_run (hx : AsymptoticImage T s g a x) (hy : AsymptoticImage T s h b y)
    (e : ∀ i, X i ≃+ Y i)
    (eq : a.relabel (fun i => (e i).toEquiv) = b)
    {k : ∀ i, U i ⇝ V i}
    (co : ∀ i, g i ⨟ k i = (p.pattern (f.n i)).embed (e i).toEquiv ⨟ h i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (k i) (x i)) (y i) ≤ ε := by
  subst b
  obtain ⟨r,rc,ra,d⟩ := hx
  obtain ⟨u,uc,ub,d'⟩ := hy
  have ht := (d.add d').add (ra.tendsto_record f (fun i => T i s) (.addEquiv e) ub rc uc)
  simp only [add_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with i hi
  refine (dist_triangle4_right _ _
    (run (k i) (run (g i) ((T i s).record (r i))))
    (run (h i) ((T i s).record (u i)))).trans ?_
  rw [dist_run, ← run_seq, co, run_seq, dist_run]
  exact hi

lemma AsymptoticImage.close (hx : AsymptoticImage T s g a x)
    {a'} {x'} (hx' : AsymptoticImage T s g a' x') (eq : a = a') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (x i) (x' i) ≤ ε := by
  subst a'
  have id (i) : (p.pattern (f.n i)).embed (AddEquiv.refl (X i)).toEquiv = idG := by
    refine (
        let cert11 := (@Schanuel.Calibration.SelectedScales.n (@p) (@f) (@i));
        let cert12 := (@Schanuel.Calibration.Plan.sky (@p) cert11);
        let cert15 := (@Schanuel.Calibration.Plan.pattern (@p) cert11);
        let cert28 := ((inferInstance : (∀ (xarg1 : (@Schanuel.Calibration.SelectedScales.I (@p) (@f))),
          (@Schanuel.Alphabet (@X (@xarg1))))) (@i));
        let cert29 := (@Schanuel.Pattern.block ℕ cert12 cert15 (@X (@i)) cert28);
        let cert45 := (@_root_.AddCommMagma.toAdd (@X (@i)) (@_root_.AddCommSemigroup.toAddCommMagma (@X (@i))
          (@_root_.AddCommMonoid.toAddCommSemigroup (@X (@i)) (@_root_.AddCommGroup.toAddCommMonoid (@X (@i))
          ((inferInstance : (∀ (xarg1 : (@Schanuel.Calibration.SelectedScales.I (@p) (@f))), (@_root_.AddCommGroup (@X
          (@xarg1))))) (@i))))));
        let cert49 := (@Schanuel.Pattern.embedEquiv ℕ cert12 cert15 (@X (@i)) (@X (@i)) cert28 cert28
          (@_root_.AddEquiv.toEquiv (@X (@i)) (@X (@i)) cert45 cert45 (@_root_.AddEquiv.refl (@X (@i)) cert45)));
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish ℕ cert12 cert29 cert29 (@Schanuel.Presentation.MatrixIso.perm ℕ
          cert12 cert29 cert29 cert49) (@Schanuel.Circuit.GateSystem.idG (@Schanuel.Presentation.ThermalReg ℕ cert12)
          (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg ℕ cert12) cert29) cert49 (@fun (xarg1 : ℕ) =>
          (@_root_.Equiv.refl (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert12 cert29)) (@xarg1))))
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert12 cert29 cert29 cert49)
          (@Schanuel.Presentation.MatrixIso.perm_idG ℕ cert12 cert29) ?_))
    intros; rfl
  refine (hx.close_run hx' (fun _ => .refl _) a.relabel_refl
    (k := fun _ => idG) (fun i => by rw [id, seq_id, id_seq]) hε).mono fun i hi => ?_
  rwa [run_id] at hi

end

/-! ## The lamp, diameter and tail estimates

`torch` is the lamp, `fire` its on state, `amount` the limit of
squared distance to cold. `stampAt` is the readout of the record,
as in `SiteStates.card`. For this state, squared distance to cold
is bounded by rescaled length, balanced to match the lamp in
the macroscopic limit.
Both have tail estimates by the general Lamp and recording APIs.
-/

variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N R : ℕ} {η : ℝ} {S : LogScale f.V}

variable (p d ι R) in
def torch : Lamp (pathRack d ι (band p R)) :=
  busLamp p (band p R) (fun n => WeightCut.radius R (p.K n)) (Ix d ι)

lemma torch_valid : (torch p d ι R).Valid p :=
  busLamp_valid _ _ _ _ (p.sized_bandRack _ ((fitsBand p R).width_bound _))

variable (f d ι R) in
abbrev see (i : f.I) := p.readout (ticker d ι (band p R)) (f.n i)

variable (d ι R) in
def amount : ℝ := 2 * ((R : ℝ) * Fintype.card (Ix d ι))

variable (E d ι R) in
abbrev fire (s : p.P) (i : f.I) := (torch p d ι R).on p (f.n i) (E i s)

variable (E d ι R) in
lemma torch_length (s : p.P) :
    Tendsto (fun i => dist (fire E d ι R s i) (StateLimit.cold _ _) ^ 2)
      f.V (𝓝 (amount d ι R)) := by
  refine ((((WeightCut.radius_tendsto R).comp f.K_grows).mul_const
    (Fintype.card (Ix d ι) : ℝ)).const_mul (2 : ℝ)).congr fun i => ?_
  rw [fire, torch, (eq_div_iff (p.log_K_pos _).ne').mpr (busLamp_dist_sq ..),
    band, WeightCut.band, Nat.add_sub_cancel, ComplexDigits.width_eq, Nat.card_eq_fintype_card,
    Function.comp_apply]
  ring

variable (f d ι R) in
abbrev photo (i : f.I) := ticker d ι (band p R) (f.n i)

variable [Recenter.Laws] (T : Relay f E Br A) {s : p.P}

def stampAt {i} (x : A i s (photo f d ι R i)) :=
  run (see f d ι R i) ((T i s).record x)

omit [Recenter.Laws] in
lemma see_cold (i : f.I) :
    run (see f d ι R i) (StateLimit.cold (E i s) _) = StateLimit.cold _ _ :=
  StateLimit.run_cold ..

variable [StateSpace.Facts]

lemma stamp_length {i : f.I} {x : A i s (photo f d ι R i)} (hx : StateSpace.Caps 0 1 x) :
    dist (stampAt T x) (StateLimit.cold _ _) ^ 2 ≤ f.scale.weight i * (A i s).length x := by
  have cold : (T i s).record ((A i s).anchor (photo f d ι R i) 0) =
      StateLimit.cold _ _ := by
    rw [(T i s).record_anchor _ le_rfl, Pattern.ghz, mul_zero, ThermalSystem.ghz_zero]
    rfl
  rw [stampAt, ← see_cold, dist_run, ← cold,
      (T i s).dist_record_sq hx (StateSpace.caps_anchor _ le_rfl zero_le_one)]
  apply mul_le_mul_of_nonneg_left _ (f.scale.nonneg i)
  simpa only [sub_zero, zero_mul, one_mul] using hx.dist_lower

variable {F : ∀ s, Measurement ((f.venue A).batch s) (ramp f) S N R η}
variable {X : SiteStates f A P d ι (band p R)}

lemma SiteStates.Valid.tail [∀ i s, (E i s).Buffered] (hx : X.Valid F) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ s (x : Node f P ι), ∀ᶠ i in f.V,
      tailNorm (StateLimit.cold _ _) ((X.card T).join (torch p d ι R) x i s) r ≤ ε := by
  obtain ⟨L,l⟩ := (torch_valid (p := p) (d := d) (ι := ι) (R := R)).fee
  obtain ⟨W,w⟩ := (fitsBand p R).width_bound (Ix d ι)
  obtain ⟨r,pos,low⟩ := exists_gt (max 0 ((L + 400 * W) / ε)) |>.imp fun _ => max_lt_iff.mp
  refine ⟨r + r, add_pos pos pos, fun s x => ?_⟩
  filter_upwards [f.tendsto.eventually l, f.tendsto.eventually w] with i li wi
  let c := StateLimit.cold (E i s) ((bandRack (ticker d ι (band p R))).post p (f.n i))
  rw [SiteReadout.join, ← StateLimit.pack_cold]
  refine (tailNorm_pack_le c _ c _ pos.le pos.le).trans ?_
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add]
  refine (add_le_add (li (E i s) r) ?_).trans ((div_lt_iff₀ hε).mp low).le
  unfold c
  rw [SiteStates.card, ← see_cold, tailNorm_run (X := StateLimit (E i s)) (see f d ι R i)]
  refine ((T i s).tailNorm_record (hx.cap ..) r).trans ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (p.log_K_pos _)).mpr wi) (by positivity)

/-! ## States seen at sites -/

variable (f d ι R) in
abbrev scopeWire (i : f.I) := (pathRack d ι (band p R)).post p (f.n i)

-- Use without_expected_type below as a performance hint,
-- helping with expected-object vs geometry-measurement unification.
variable (s F) in
/-- An observation. Used for both interpolation disks and
individual site samples. The eventual upper bound `length`
lets us read off bounds by constants and by lamp. -/
structure SiteEstimate (t : f.I → Holonomy.Site P ι)
    (y : ∀ i, StateLimit (E i s) (scopeWire f d ι R i)) : Prop where
  gentle : ControlledProfile (ramp f) d t
  main : AsymptoticImage T s (see f d ι R) (without_expected_type body d (F s) t) y
  length {D : f.I → ℝ} {m : ℝ} (hd : Tendsto D f.V (𝓝 m)) (hm : amount d ι R < m) :
    ∀ᶠ i in f.V, dist (y i) (StateLimit.cold _ _) ^ 2 ≤ D i

variable (size : ∀ j : Ix d ι, deg j ≤ N) {t : f.I → Holonomy.Site P ι}

include size in
lemma sight (ht : ControlledProfile (ramp f) d t)
    {x : StateFamily ((f.venue A).batch s) (photo f d ι R)}
    (cap : ∀ i, StateSpace.Caps 0 1 (x i)) (showing : x.Represents (without_expected_type body d (F s) t)) :
    SiteEstimate T s F t (fun i => stampAt T (x i)) where
  gentle := ht
  main := ⟨x,.of_forall cap,showing,tendsto_const_nhds.congr fun _ => (dist_self _).symm⟩
  length hd hm := by
    have len := showing.length_eq.trans (body_length (F s) size ht)
    have upper := (f.scale.eval_tendsto_iff.mp len).eventually_lt hd hm
    exact upper.mono fun i hi => (stamp_length T (cap i)).trans hi.le

include size in
lemma SiteStates.Valid.sightAt (hx : X.Valid F) (s) {r} (ht : Tendsto t f.V (𝓝 r)) :
    SiteEstimate T s F t (fun i => X.card T i s (t i) r) :=
  sight T size (calm ht) (fun _ => hx.cap ..) (hx.represents s ht)

variable {T}
variable {y : ∀ i, StateLimit (E i s) (scopeWire f d ι R i)}
variable {ε : ℝ}

include size in
lemma SiteEstimate.close (ht : SiteEstimate T s F t y) {t' y'} (ht' : SiteEstimate T s F t' y')
    {r} (h : Tendsto t f.V (𝓝 r)) (h' : Tendsto t' f.V (𝓝 r))
    (shy : RapidlyClose (ramp f) t t') (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (y i) (y' i) ≤ ε :=
  ht.main.close ht'.main (body_stable (F s) size h h' shy) hε

lemma SiteEstimate.bound (ht : SiteEstimate T s F t y) :
    ∀ᶠ i in f.V, dist (y i) (StateLimit.cold _ _) ≤ √(amount d ι R + 1) :=
  (ht.length tendsto_const_nhds (lt_add_one _)).mono fun _ h => Real.le_sqrt_of_sq_le h

variable [DigitScale.Facts]

-- Thermal correspondence with the trivial-profile measurement.
lemma radiates_fire :
    AsymptoticImage T s (see f d ι R) (without_expected_type hood d ι (F s))
      (fire E d ι R s) := by
  obtain ⟨x,represents,cap⟩ := (hood_band (d := d) (ι := ι) (F s)).exists_everywhere
  refine ⟨x,.of_forall cap,represents,?_⟩
  rw [hood_step] at represents
  exact busLamp_record f (fun i => T i s) _ _ _ (.of_forall cap) represents

variable (f d ι R) in
abbrev peer (i : f.I) :=
  invG ((p.pattern (f.n i)).zip (photo f d ι R i) (photo f d ι R i)) ⨟
    see f d ι R i ⨷ see f d ι R i

lemma SiteEstimate.joint (ht : SiteEstimate T s F t y) :
    AsymptoticImage T s (peer f d ι R) (without_expected_type cloth d (F s) t)
      (fun i => fire E d ι R s i ⊠ y i) :=
  (radiates_fire (F := F)).pack ht.main

include size in
lemma SiteStates.Valid.joint (hx : X.Valid F) (x : Node f P ι) :
    AsymptoticImage T s (peer f d ι R) (without_expected_type cloth d (F s) x.site)
      (fun i => (X.card T).join (torch p d ι R) x i s) :=
  (hx.sightAt T size s x.tendsto).joint

/-! ## Returns, interpolation and the calibration loop -/

include size

variable (T)

variable (d ι R) in
def breadth := √(amount d ι R + 1) + √(amount d ι R + 1)

lemma SiteEstimate.report (ht : SiteEstimate T s F t y) (hx : X.Valid F) :
    TravelEstimate (X.card T) (torch p d ι R) s (breadth d ι R) t
      (fun i => fire E d ι R s i ⊠ y i) where
  diameter x := by
    filter_upwards [ht.bound, (hx.sightAt T size s x.tendsto).bound] with i a b
    rw [SiteReadout.join, dist_pack_left]
    exact (dist_triangle_right ..).trans (add_le_add a b)
  home x h shy _ hε := by
    filter_upwards [ht.close size (hx.sightAt T size s x.tendsto) h x.tendsto shy hε] with i hi
    rw [SiteReadout.join, dist_pack_left]
    exact hi
  twist x j a t' h shy mon _ hε := by
    simp only [dist_comm (fire _ _ _ _ _ _ ⊠ _)]
    refine (hx.joint size x).close_run ht.joint (fun i => pairAdd d _ j (a i)) ?_ ?_ hε
    · have q := relabel_pairAdd (F s) size (calm h) ht.gentle j a mon
      rw [cloth,body_stable (F s) size h x.tendsto shy] at q
      exact q
    · intro i
      refine (
          let cert12 := (@Schanuel.Calibration.SelectedScales.n (@p) (@f) (@i));
          let cert13 := (@Schanuel.Calibration.Plan.sky (@p) cert12);
          let cert16 := (@Schanuel.Calibration.Plan.pattern (@p) cert12);
          let cert23 := (@Schanuel.PathProfiles.photo (@p) (@f) (@d) (@ι) (@R) (@i));
          let cert24 := (@_root_.Prod cert23 cert23);
          let cert32 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert24 (@Schanuel.Alphabet.instProd cert23 cert23
            (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
            (f.n i))))));
          let cert39 := (@Schanuel.Specialization.band (@p) (@R));
          let cert41 := (@Schanuel.Calibration.Rack.post (@Schanuel.PathTransport.duoRack (@d) (@ι) (inferInstanceAs
            (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) cert39) (@p) cert12);
          let cert44 := (@Schanuel.Presentation.ThermalReg ℕ cert13);
          let cert46 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg ℕ cert13);
          let cert50 := (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39);
          let cert55 := (@fun (xarg1 : ℕ) => (@Schanuel.PathTransport.Speed.instFintypeComplexDigitsIx (@ι) (inferInstanceAs
            (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) (@d) (@Schanuel.Specialization.band (@p)
            (@R) (@xarg1))));
          let cert65 := (@fun (xarg1 : ℕ) => let cert64 := (@fun (xarg2 : (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39
            (@xarg1))) => (@fun (xarg3 : (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39 (@xarg1))) =>
            (@Schanuel.PathTransport.Speed.instDecidableEqComplexDigitsIx (@ι) (inferInstanceAs (@_root_.Fintype (@ι)))
            (inferInstanceAs (@_root_.DecidableEq (@ι))) (@d) (@Schanuel.Specialization.band (@p) (@R) (@xarg1)) (@xarg2)
            (@xarg3))));
          cert64);
          let cert69 := (@Schanuel.Calibration.Rack.post (@Schanuel.Calibration.bandRack cert50 cert55 cert65 (fun (n : ℕ) =>
            (inferInstance : Nonempty (Ix d ι → Line (band p R n))))) (@p) cert12);
          let cert70 := (@Schanuel.Circuit.GateSystem.pair cert44 cert46 cert69 cert69);
          let cert71 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert23 (inferInstance : Alphabet (Ix d ι → Line (band p R
            (f.n i)))));
          let cert72 := (@Schanuel.Circuit.GateSystem.pair cert44 cert46 cert71 cert71);
          let cert76 := (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23 (inferInstance : Alphabet (Ix d ι → Line
            (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))));
          let cert77 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert72 cert32 cert76);
          let cert78 := (@Schanuel.Circuit.GateSystem.invG cert44 cert46 cert72 cert32 cert77);
          let cert84 := (@Schanuel.Calibration.Rack.post (@Schanuel.Calibration.Plan.block (@p) cert50 (fun (n : ℕ) =>
            (inferInstance : Alphabet (Ix d ι → Line (band p R n))))) (@p) cert12);
          let cert86 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι →
            Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
            cert12);
          let cert87 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert84 cert69 cert86);
          let cert88 := (@Schanuel.Circuit.GateSystem.par cert44 cert46 cert84 cert84 cert69 cert69 cert87 cert87);
          let cert89 := (@Schanuel.Circuit.GateSystem.seq cert44 cert46 cert32 cert72 cert70 cert78 cert88);
          let cert93 := (@Schanuel.Specialization.band (@p) (@R) cert12);
          let cert103 := (@fun (xarg1 : ℕ) => let cert102 := (@Schanuel.PathTransport.pairPerm (@P) (@d) cert93
            (@Schanuel.Calibration.Site (@xarg1)) (@ι) (inferInstanceAs (@_root_.Fintype (@ι))) (inferInstanceAs
            (@_root_.DecidableEq (@ι))) (@j) (@a (@i)));
          cert102);
          let cert104 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert41 cert41 cert103);
          let cert108 := (@Schanuel.Holonomy.Ix (@d) (@ι));
          let cert114 := (@Schanuel.Holonomy.W (@d));
          let cert10 := (@Schanuel.Calibration.SelectedScales.I (@p) (@f));
          let cert135 := (@Schanuel.Alphabet.instForallOfFinite cert108 (@fun (xarg1 : cert108) => (@Schanuel.Line cert93))
            (@_root_.Pi.finite (@ι) (@fun (xarg1 : (@ι)) => cert114) (@_root_.Finite.of_fintype (@ι) (inferInstanceAs
            (@_root_.Fintype (@ι)))) (@fun (xarg1 : (@ι)) => (@_root_.Finite.of_fintype cert114
            (@Curves.instFintypeWordOfFinite (@_root_.Bool) (@d) (@_root_.Bool.instFinite))))) (@fun (xarg1 : cert108) =>
            ((@fun (xarg2 : cert10) => let cert127 := (@Schanuel.Specialization.band (@p) (@R)
            (@Schanuel.Calibration.SelectedScales.n (@p) (@f) (@xarg2)));
          let cert128 := (@Schanuel.Bits cert127);
          let cert130 := (@Schanuel.Alphabet.instZModHPowNatOfNat cert127);
          (@Schanuel.Alphabet.instProd cert128 cert128 cert130 cert130)) (@i))));
          let cert136 := (@Schanuel.Alphabet.instProd cert23 cert23 cert135 cert135);
          let cert137 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert24 cert136);
          let cert161 := (@_root_.OAI.Analysis.Scale.U cert10 (@Schanuel.Growth.ScaledFamily.toScale cert10
            (@Schanuel.DiskDiagram.DiagramScale.batch cert10 (@Schanuel.Calibration.Plan.P (@p))
            (@Schanuel.Calibration.SelectedScales.venue (@p) (@f) (@A)) (@s))));
          let cert163 := (@Schanuel.Specialization.ramp (@p) (@f));
          let cert164 := (@Schanuel.MovingFlags.screen cert10 cert161 cert163 (@R) (@i));
          let cert165 := (@Schanuel.ComplexDigits cert164 cert108);
          let cert195 := (@_root_.Pi.addCommGroup cert108 (@fun (xarg1 : cert108) => (@Schanuel.Line cert164)) (@fun (xarg1 :
            cert108) => ((@fun (xarg2 : cert10) => let cert169 := (@Schanuel.MovingFlags.screen cert10 cert161 cert163 (@R)
            (@xarg2));
          let cert170 := (@Schanuel.Bits cert169);
          let cert190 := (@_root_.Ring.toAddCommGroup cert170 (@_root_.CommRing.toRing cert170 (@_root_.ZMod.commRing
            (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert169))));
          (@_root_.Prod.instAddCommGroup cert170 cert170 cert190 cert190)) (@i))));
          let cert200 := (@_root_.AddCommMagma.toAdd cert24 (@_root_.AddCommSemigroup.toAddCommMagma cert24
            (@_root_.AddCommMonoid.toAddCommSemigroup cert24 (@_root_.AddCommGroup.toAddCommMonoid cert24
            (@_root_.Prod.instAddCommGroup cert165 cert165 cert195 cert195)))));
          let cert203 := (@_root_.AddEquiv.toEquiv cert24 cert24 cert200 cert200 (@Schanuel.PathProfiles.pairAdd (@P) (@d)
            (@ι) (inferInstanceAs (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) cert93 (@j) (@a
            (@i))));
          let cert204 := (@Schanuel.Pattern.embedEquiv ℕ cert13 cert16 cert24 cert24 cert136 cert136 cert203);
          let cert205 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert137 cert137 cert204);
          let cert245 := (@fun (xarg1 : ℕ) => let cert213 := (@Schanuel.Presentation.Frame.idx ℕ
            (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
          let cert222 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
          let cert216 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
          let cert225 := (@_root_.Equiv.symm cert222 cert213 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
            (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
            (f.n i)))) (@xarg1)));
          let cert229 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
          let cert232 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
          let cert233 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
            → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
            cert12 (@xarg1));
          let cert234 := (@_root_.Equiv.prodCongr cert229 cert232 cert229 cert232 cert233 cert233);
          let cert235 := (@_root_.Equiv.trans cert213 cert222 cert216 cert225 cert234);
          cert235);
          let cert253 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert84 cert69 cert86);
          let cert255 := (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert32 cert72 cert70 cert78 cert88
            (@fun (xarg1 : ℕ) => let cert222 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
          let cert213 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
          let cert225 := (@_root_.Equiv.symm cert222 cert213 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
            (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
            (f.n i)))) (@xarg1)));
          cert225) (@fun (xarg1 : ℕ) => let cert229 := (@Schanuel.Presentation.Frame.idx ℕ
            (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
          let cert232 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
          let cert233 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
            → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
            cert12 (@xarg1));
          let cert234 := (@_root_.Equiv.prodCongr cert229 cert232 cert229 cert232 cert233 cert233);
          cert234) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv ℕ cert13 cert72 cert32 cert77 cert76
            (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert72 cert32 cert76))
            (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar ℕ cert13 cert84 cert69 cert84 cert69 cert87 cert87 cert86
            cert86 cert253 cert253));
          (@Schanuel.Presentation.MatrixIso.PermTrace.finish ℕ cert13 cert32 cert41 (@Schanuel.Circuit.GateSystem.seq cert44
            cert46 cert32 cert70 cert41 cert89 cert104) (@Schanuel.Circuit.GateSystem.seq cert44 cert46 cert137 cert137
            cert70 cert205 cert89) (@fun (xarg1 : ℕ) => let cert213 := (@Schanuel.Presentation.Frame.idx ℕ
            (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
          let cert216 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
          let cert222 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
          let cert225 := (@_root_.Equiv.symm cert222 cert213 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
            (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
            (f.n i)))) (@xarg1)));
          let cert229 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
          let cert232 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
          let cert233 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
            → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
            cert12 (@xarg1));
          let cert234 := (@_root_.Equiv.prodCongr cert229 cert232 cert229 cert232 cert233 cert233);
          let cert235 := (@_root_.Equiv.trans cert213 cert222 cert216 cert225 cert234);
          let cert102 := (@Schanuel.PathTransport.pairPerm (@P) (@d) cert93 (@Schanuel.Calibration.Site (@xarg1)) (@ι)
            (inferInstanceAs (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) (@j) (@a (@i)));
          (@_root_.Equiv.trans cert213 cert216 (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert41)) (@xarg1)) cert235 cert102)) (@fun (xarg1 : ℕ) => let
            cert240 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert137)) (@xarg1));
          let cert216 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
          let cert213 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
          let cert222 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
          let cert225 := (@_root_.Equiv.symm cert222 cert213 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
            (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
            (f.n i)))) (@xarg1)));
          let cert229 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
          let cert232 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
            (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
          let cert233 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
            → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
            cert12 (@xarg1));
          let cert234 := (@_root_.Equiv.prodCongr cert229 cert232 cert229 cert232 cert233 cert233);
          let cert235 := (@_root_.Equiv.trans cert213 cert222 cert216 cert225 cert234);
          (@_root_.Equiv.trans cert240 cert240 cert216 (@Schanuel.Pattern.embedEquiv ℕ cert13 cert16 cert24 cert24 cert136
            cert136 cert203 (@xarg1)) cert235)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert32 cert70
            cert41 cert89 cert104 cert245 cert103 cert255 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert41
            cert41 cert103)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert137 cert137 cert70 cert205
            cert89 cert204 cert245 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert137 cert137 cert204)
            cert255) ?_))
      intros
      rfl

lemma SiteStates.Valid.passage (hx : X.Valid F) (s) :
    Passage (X.card T) (torch p d ι R) s (breadth d ι R) := by
  intro k safe
  obtain ⟨r,hol,cap,represents⟩ := bodyDisc (F s) size safe
  refine ⟨fun i z => fire E d ι R s i ⊠ stampAt T (d := d) (ι := ι) (R := R) (r i z),
    fun i => ?_, fun w => ?_⟩
  · exact (WHolo.const _ _).map₂
      (((T i s).wholo_record (hol i) (cap i)).map (PreservesInterpolation.wMap_run (see f d ι R i))) PreservesInterpolation.wMap_pack
  · exact (sight T size (safe.calm w) (fun i => cap i _ (w i).2) (represents w)).report T size hx

theorem SiteStates.Valid.contract [∀ i s, (E i s).Kit] [HasMarkedCover] [CauchyBound] [ShearLaws]
    (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns)
    (hx : X.Valid F) :
    Contract (fun i s => (E i s).pal) (torch p d ι R) (X.card T) where
  valid := torch_valid
  length s _ _ ht ε hε :=
    (hx.sightAt T size s ht).length ((torch_length E d ι R s).add_const ε)
      (lt_add_of_pos_right _ hε)
  stable s _ _ _ ht hu shy _ :=
    (hx.sightAt T size s ht).close size (hx.sightAt T size s hu) ht hu shy
  tail := hx.tail T
  cable s x u v green _ hε := by
    have st := hx.joint (T := T) (s := s) size x
    refine st.close_run st (fun i => cableAdd _ u v)
      (relabel_cable (F s) size (calm x.tendsto) u v green) ?_ hε
    intro i
    refine (
        let cert12 := (@Schanuel.Calibration.SelectedScales.n (@p) (@f) (@i));
        let cert13 := (@Schanuel.Calibration.Plan.sky (@p) cert12);
        let cert16 := (@Schanuel.Calibration.Plan.pattern (@p) cert12);
        let cert23 := (@Schanuel.PathProfiles.photo (@p) (@f) (@d) (@ι) (@R) (@i));
        let cert24 := (@_root_.Prod cert23 cert23);
        let cert32 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert24 (@Schanuel.Alphabet.instProd cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i))))));
        let cert39 := (@Schanuel.Specialization.band (@p) (@R));
        let cert41 := (@Schanuel.Calibration.Rack.post (@Schanuel.PathTransport.duoRack (@d) (@ι) (inferInstanceAs
          (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) cert39) (@p) cert12);
        let cert44 := (@Schanuel.Presentation.ThermalReg ℕ cert13);
        let cert46 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg ℕ cert13);
        let cert50 := (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39);
        let cert55 := (@fun (xarg1 : ℕ) => (@Schanuel.PathTransport.Speed.instFintypeComplexDigitsIx (@ι) (inferInstanceAs
          (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) (@d) (@Schanuel.Specialization.band (@p)
          (@R) (@xarg1))));
        let cert65 := (@fun (xarg1 : ℕ) => let cert64 := (@fun (xarg2 : (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39
          (@xarg1))) => (@fun (xarg3 : (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39 (@xarg1))) =>
          (@Schanuel.PathTransport.Speed.instDecidableEqComplexDigitsIx (@ι) (inferInstanceAs (@_root_.Fintype (@ι)))
          (inferInstanceAs (@_root_.DecidableEq (@ι))) (@d) (@Schanuel.Specialization.band (@p) (@R) (@xarg1)) (@xarg2)
          (@xarg3))));
        cert64);
        let cert69 := (@Schanuel.Calibration.Rack.post (@Schanuel.Calibration.bandRack cert50 cert55 cert65 (fun (n : ℕ) =>
          (inferInstance : Nonempty (Ix d ι → Line (band p R n))))) (@p) cert12);
        let cert70 := (@Schanuel.Circuit.GateSystem.pair cert44 cert46 cert69 cert69);
        let cert71 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert23 (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))));
        let cert72 := (@Schanuel.Circuit.GateSystem.pair cert44 cert46 cert71 cert71);
        let cert76 := (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23 (inferInstance : Alphabet (Ix d ι → Line
          (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))));
        let cert77 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert72 cert32 cert76);
        let cert78 := (@Schanuel.Circuit.GateSystem.invG cert44 cert46 cert72 cert32 cert77);
        let cert84 := (@Schanuel.Calibration.Rack.post (@Schanuel.Calibration.Plan.block (@p) cert50 (fun (n : ℕ) =>
          (inferInstance : Alphabet (Ix d ι → Line (band p R n))))) (@p) cert12);
        let cert86 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι →
          Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12);
        let cert87 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert84 cert69 cert86);
        let cert88 := (@Schanuel.Circuit.GateSystem.par cert44 cert46 cert84 cert84 cert69 cert69 cert87 cert87);
        let cert89 := (@Schanuel.Circuit.GateSystem.seq cert44 cert46 cert32 cert72 cert70 cert78 cert88);
        let cert91 := (@Schanuel.Specialization.band (@p) (@R) cert12);
        let cert95 := (@Schanuel.Holonomy.Ix (@d) (@ι));
        let cert98 := (@Schanuel.Holonomy.W (@d));
        let cert99 := (@fun (xarg2 : (@ι)) => cert98);
        let cert103 := (@Curves.instFintypeWordOfFinite (@_root_.Bool) (@d) (@_root_.Bool.instFinite));
        let cert111 := (@fun (xarg1 : ℕ) => let cert110 := (@Schanuel.PathTransport.cable cert91
          (@Schanuel.Calibration.Site (@xarg1)) cert95 (@_root_.Pi.instFintype (@ι) cert99 (inferInstanceAs
          (@_root_.DecidableEq (@ι))) (inferInstanceAs (@_root_.Fintype (@ι))) (@fun (xarg2 : (@ι)) => cert103)) (@u) (@v));
        cert110);
        let cert112 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert41 cert41 cert111);
        let cert10 := (@Schanuel.Calibration.SelectedScales.I (@p) (@f));
        let cert134 := (@Schanuel.Alphabet.instForallOfFinite cert95 (@fun (xarg1 : cert95) => (@Schanuel.Line cert91))
          (@_root_.Pi.finite (@ι) cert99 (@_root_.Finite.of_fintype (@ι) (inferInstanceAs (@_root_.Fintype (@ι)))) (@fun
          (xarg1 : (@ι)) => (@_root_.Finite.of_fintype cert98 cert103))) (@fun (xarg1 : cert95) => ((@fun (xarg2 : cert10)
          => let cert126 := (@Schanuel.Specialization.band (@p) (@R) (@Schanuel.Calibration.SelectedScales.n (@p) (@f)
          (@xarg2)));
        let cert127 := (@Schanuel.Bits cert126);
        let cert129 := (@Schanuel.Alphabet.instZModHPowNatOfNat cert126);
        (@Schanuel.Alphabet.instProd cert127 cert127 cert129 cert129)) (@i))));
        let cert135 := (@Schanuel.Alphabet.instProd cert23 cert23 cert134 cert134);
        let cert136 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert24 cert135);
        let cert160 := (@_root_.OAI.Analysis.Scale.U cert10 (@Schanuel.Growth.ScaledFamily.toScale cert10
          (@Schanuel.DiskDiagram.DiagramScale.batch cert10 (@Schanuel.Calibration.Plan.P (@p))
          (@Schanuel.Calibration.SelectedScales.venue (@p) (@f) (@A)) (@s))));
        let cert162 := (@Schanuel.Specialization.ramp (@p) (@f));
        let cert163 := (@Schanuel.MovingFlags.screen cert10 cert160 cert162 (@R) (@i));
        let cert164 := (@Schanuel.ComplexDigits cert163 cert95);
        let cert194 := (@_root_.Pi.addCommGroup cert95 (@fun (xarg1 : cert95) => (@Schanuel.Line cert163)) (@fun (xarg1 :
          cert95) => ((@fun (xarg2 : cert10) => let cert168 := (@Schanuel.MovingFlags.screen cert10 cert160 cert162 (@R)
          (@xarg2));
        let cert169 := (@Schanuel.Bits cert168);
        let cert189 := (@_root_.Ring.toAddCommGroup cert169 (@_root_.CommRing.toRing cert169 (@_root_.ZMod.commRing
          (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert168))));
        (@_root_.Prod.instAddCommGroup cert169 cert169 cert189 cert189)) (@i))));
        let cert199 := (@_root_.AddCommMagma.toAdd cert24 (@_root_.AddCommSemigroup.toAddCommMagma cert24
          (@_root_.AddCommMonoid.toAddCommSemigroup cert24 (@_root_.AddCommGroup.toAddCommMonoid cert24
          (@_root_.Prod.instAddCommGroup cert164 cert164 cert194 cert194)))));
        let cert202 := (@_root_.AddEquiv.toEquiv cert24 cert24 cert199 cert199 (@Schanuel.PathProfiles.cableAdd (@d) (@ι)
          (inferInstanceAs (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) cert91 (@u) (@v)));
        let cert203 := (@Schanuel.Pattern.embedEquiv ℕ cert13 cert16 cert24 cert24 cert135 cert135 cert202);
        let cert204 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert136 cert136 cert203);
        let cert244 := (@fun (xarg1 : ℕ) => let cert212 := (@Schanuel.Presentation.Frame.idx ℕ
          (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert215 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
        let cert224 := (@_root_.Equiv.symm cert221 cert212 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        let cert228 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert231 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert232 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert233 := (@_root_.Equiv.prodCongr cert228 cert231 cert228 cert231 cert232 cert232);
        let cert234 := (@_root_.Equiv.trans cert212 cert221 cert215 cert224 cert233);
        cert234);
        let cert252 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert84 cert69 cert86);
        let cert254 := (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert32 cert72 cert70 cert78 cert88
          (@fun (xarg1 : ℕ) => let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert212 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert224 := (@_root_.Equiv.symm cert221 cert212 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        cert224) (@fun (xarg1 : ℕ) => let cert228 := (@Schanuel.Presentation.Frame.idx ℕ
          (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert231 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert232 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert233 := (@_root_.Equiv.prodCongr cert228 cert231 cert228 cert231 cert232 cert232);
        cert233) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv ℕ cert13 cert72 cert32 cert77 cert76
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert72 cert32 cert76))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar ℕ cert13 cert84 cert69 cert84 cert69 cert87 cert87 cert86
          cert86 cert252 cert252));
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish ℕ cert13 cert32 cert41 (@Schanuel.Circuit.GateSystem.seq cert44
          cert46 cert32 cert70 cert41 cert89 cert112) (@Schanuel.Circuit.GateSystem.seq cert44 cert46 cert136 cert136
          cert70 cert204 cert89) (@fun (xarg1 : ℕ) => let cert212 := (@Schanuel.Presentation.Frame.idx ℕ
          (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert215 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
        let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert224 := (@_root_.Equiv.symm cert221 cert212 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        let cert228 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert231 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert232 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert233 := (@_root_.Equiv.prodCongr cert228 cert231 cert228 cert231 cert232 cert232);
        let cert234 := (@_root_.Equiv.trans cert212 cert221 cert215 cert224 cert233);
        let cert110 := (@Schanuel.PathTransport.cable cert91 (@Schanuel.Calibration.Site (@xarg1)) cert95
          (@_root_.Pi.instFintype (@ι) cert99 (inferInstanceAs (@_root_.DecidableEq (@ι))) (inferInstanceAs
          (@_root_.Fintype (@ι))) (@fun (xarg2 : (@ι)) => cert103)) (@u) (@v));
        (@_root_.Equiv.trans cert212 cert215 (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert41)) (@xarg1)) cert234 cert110)) (@fun (xarg1 : ℕ) => let
          cert239 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert136)) (@xarg1));
        let cert215 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
        let cert212 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert224 := (@_root_.Equiv.symm cert221 cert212 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        let cert228 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert231 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert232 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert233 := (@_root_.Equiv.prodCongr cert228 cert231 cert228 cert231 cert232 cert232);
        let cert234 := (@_root_.Equiv.trans cert212 cert221 cert215 cert224 cert233);
        (@_root_.Equiv.trans cert239 cert239 cert215 (@Schanuel.Pattern.embedEquiv ℕ cert13 cert16 cert24 cert24 cert135
          cert135 cert202 (@xarg1)) cert234)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert32 cert70
          cert41 cert89 cert112 cert244 cert111 cert254 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert41
          cert41 cert111)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert136 cert136 cert70 cert204
          cert89 cert203 cert244 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert136 cert136 cert203)
          cert254) ?_))
    intros
    rfl
  mirror s x _ hε := by
    have st := hx.joint (T := T) (s := s) size x
    refine st.close_run st (fun i => mirrorAdd d ι _) (relabel_mirror (F s)) ?_ hε
    intro i
    refine (
        let cert12 := (@Schanuel.Calibration.SelectedScales.n (@p) (@f) (@i));
        let cert13 := (@Schanuel.Calibration.Plan.sky (@p) cert12);
        let cert16 := (@Schanuel.Calibration.Plan.pattern (@p) cert12);
        let cert23 := (@Schanuel.PathProfiles.photo (@p) (@f) (@d) (@ι) (@R) (@i));
        let cert24 := (@_root_.Prod cert23 cert23);
        let cert32 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert24 (@Schanuel.Alphabet.instProd cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i))))));
        let cert39 := (@Schanuel.Specialization.band (@p) (@R));
        let cert41 := (@Schanuel.Calibration.Rack.post (@Schanuel.PathTransport.duoRack (@d) (@ι) (inferInstanceAs
          (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) cert39) (@p) cert12);
        let cert44 := (@Schanuel.Presentation.ThermalReg ℕ cert13);
        let cert46 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg ℕ cert13);
        let cert50 := (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39);
        let cert55 := (@fun (xarg1 : ℕ) => (@Schanuel.PathTransport.Speed.instFintypeComplexDigitsIx (@ι) (inferInstanceAs
          (@_root_.Fintype (@ι))) (inferInstanceAs (@_root_.DecidableEq (@ι))) (@d) (@Schanuel.Specialization.band (@p)
          (@R) (@xarg1))));
        let cert65 := (@fun (xarg1 : ℕ) => let cert64 := (@fun (xarg2 : (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39
          (@xarg1))) => (@fun (xarg3 : (@Schanuel.PathProfiles.ticker (@d) (@ι) cert39 (@xarg1))) =>
          (@Schanuel.PathTransport.Speed.instDecidableEqComplexDigitsIx (@ι) (inferInstanceAs (@_root_.Fintype (@ι)))
          (inferInstanceAs (@_root_.DecidableEq (@ι))) (@d) (@Schanuel.Specialization.band (@p) (@R) (@xarg1)) (@xarg2)
          (@xarg3))));
        cert64);
        let cert69 := (@Schanuel.Calibration.Rack.post (@Schanuel.Calibration.bandRack cert50 cert55 cert65 (fun (n : ℕ) =>
          (inferInstance : Nonempty (Ix d ι → Line (band p R n))))) (@p) cert12);
        let cert70 := (@Schanuel.Circuit.GateSystem.pair cert44 cert46 cert69 cert69);
        let cert71 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert23 (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))));
        let cert72 := (@Schanuel.Circuit.GateSystem.pair cert44 cert46 cert71 cert71);
        let cert76 := (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23 (inferInstance : Alphabet (Ix d ι → Line
          (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))));
        let cert77 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert72 cert32 cert76);
        let cert78 := (@Schanuel.Circuit.GateSystem.invG cert44 cert46 cert72 cert32 cert77);
        let cert84 := (@Schanuel.Calibration.Rack.post (@Schanuel.Calibration.Plan.block (@p) cert50 (fun (n : ℕ) =>
          (inferInstance : Alphabet (Ix d ι → Line (band p R n))))) (@p) cert12);
        let cert86 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι →
          Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12);
        let cert87 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert84 cert69 cert86);
        let cert88 := (@Schanuel.Circuit.GateSystem.par cert44 cert46 cert84 cert84 cert69 cert69 cert87 cert87);
        let cert89 := (@Schanuel.Circuit.GateSystem.seq cert44 cert46 cert32 cert72 cert70 cert78 cert88);
        let cert91 := (@Schanuel.Specialization.band (@p) (@R) cert12);
        let cert95 := (@Schanuel.Holonomy.Ix (@d) (@ι));
        let cert97 := (@fun (xarg1 : ℕ) => let cert96 := (@Schanuel.PathTransport.mirror cert91 (@Schanuel.Calibration.Site
          (@xarg1)) cert95);
        cert96);
        let cert98 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert41 cert41 cert97);
        let cert106 := (@Schanuel.Holonomy.W (@d));
        let cert10 := (@Schanuel.Calibration.SelectedScales.I (@p) (@f));
        let cert127 := (@Schanuel.Alphabet.instForallOfFinite cert95 (@fun (xarg1 : cert95) => (@Schanuel.Line cert91))
          (@_root_.Pi.finite (@ι) (@fun (xarg1 : (@ι)) => cert106) (@_root_.Finite.of_fintype (@ι) (inferInstanceAs
          (@_root_.Fintype (@ι)))) (@fun (xarg1 : (@ι)) => (@_root_.Finite.of_fintype cert106
          (@Curves.instFintypeWordOfFinite (@_root_.Bool) (@d) (@_root_.Bool.instFinite))))) (@fun (xarg1 : cert95) =>
          ((@fun (xarg2 : cert10) => let cert119 := (@Schanuel.Specialization.band (@p) (@R)
          (@Schanuel.Calibration.SelectedScales.n (@p) (@f) (@xarg2)));
        let cert120 := (@Schanuel.Bits cert119);
        let cert122 := (@Schanuel.Alphabet.instZModHPowNatOfNat cert119);
        (@Schanuel.Alphabet.instProd cert120 cert120 cert122 cert122)) (@i))));
        let cert128 := (@Schanuel.Alphabet.instProd cert23 cert23 cert127 cert127);
        let cert129 := (@Schanuel.Pattern.block ℕ cert13 cert16 cert24 cert128);
        let cert153 := (@_root_.OAI.Analysis.Scale.U cert10 (@Schanuel.Growth.ScaledFamily.toScale cert10
          (@Schanuel.DiskDiagram.DiagramScale.batch cert10 (@Schanuel.Calibration.Plan.P (@p))
          (@Schanuel.Calibration.SelectedScales.venue (@p) (@f) (@A)) (@s))));
        let cert155 := (@Schanuel.Specialization.ramp (@p) (@f));
        let cert156 := (@Schanuel.MovingFlags.screen cert10 cert153 cert155 (@R) (@i));
        let cert157 := (@Schanuel.ComplexDigits cert156 cert95);
        let cert187 := (@_root_.Pi.addCommGroup cert95 (@fun (xarg1 : cert95) => (@Schanuel.Line cert156)) (@fun (xarg1 :
          cert95) => ((@fun (xarg2 : cert10) => let cert161 := (@Schanuel.MovingFlags.screen cert10 cert153 cert155 (@R)
          (@xarg2));
        let cert162 := (@Schanuel.Bits cert161);
        let cert182 := (@_root_.Ring.toAddCommGroup cert162 (@_root_.CommRing.toRing cert162 (@_root_.ZMod.commRing
          (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert161))));
        (@_root_.Prod.instAddCommGroup cert162 cert162 cert182 cert182)) (@i))));
        let cert192 := (@_root_.AddCommMagma.toAdd cert24 (@_root_.AddCommSemigroup.toAddCommMagma cert24
          (@_root_.AddCommMonoid.toAddCommSemigroup cert24 (@_root_.AddCommGroup.toAddCommMonoid cert24
          (@_root_.Prod.instAddCommGroup cert157 cert157 cert187 cert187)))));
        let cert195 := (@_root_.AddEquiv.toEquiv cert24 cert24 cert192 cert192 (@Schanuel.PathProfiles.mirrorAdd (@d) (@ι)
          cert91));
        let cert196 := (@Schanuel.Pattern.embedEquiv ℕ cert13 cert16 cert24 cert24 cert128 cert128 cert195);
        let cert197 := (@Schanuel.Presentation.MatrixIso.perm ℕ cert13 cert129 cert129 cert196);
        let cert237 := (@fun (xarg1 : ℕ) => let cert205 := (@Schanuel.Presentation.Frame.idx ℕ
          (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert214 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert208 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
        let cert217 := (@_root_.Equiv.symm cert214 cert205 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert224 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert225 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert226 := (@_root_.Equiv.prodCongr cert221 cert224 cert221 cert224 cert225 cert225);
        let cert227 := (@_root_.Equiv.trans cert205 cert214 cert208 cert217 cert226);
        cert227);
        let cert245 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert84 cert69 cert86);
        let cert247 := (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert32 cert72 cert70 cert78 cert88
          (@fun (xarg1 : ℕ) => let cert214 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert205 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert217 := (@_root_.Equiv.symm cert214 cert205 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        cert217) (@fun (xarg1 : ℕ) => let cert221 := (@Schanuel.Presentation.Frame.idx ℕ
          (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert224 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert225 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert226 := (@_root_.Equiv.prodCongr cert221 cert224 cert221 cert224 cert225 cert225);
        cert226) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv ℕ cert13 cert72 cert32 cert77 cert76
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert72 cert32 cert76))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar ℕ cert13 cert84 cert69 cert84 cert69 cert87 cert87 cert86
          cert86 cert245 cert245));
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish ℕ cert13 cert32 cert41 (@Schanuel.Circuit.GateSystem.seq cert44
          cert46 cert32 cert70 cert41 cert89 cert98) (@Schanuel.Circuit.GateSystem.seq cert44 cert46 cert129 cert129 cert70
          cert197 cert89) (@fun (xarg1 : ℕ) => let cert205 := (@Schanuel.Presentation.Frame.idx ℕ
          (@Schanuel.Presentation.Reg.toFrame ℕ (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert208 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
        let cert214 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert217 := (@_root_.Equiv.symm cert214 cert205 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert224 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert225 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert226 := (@_root_.Equiv.prodCongr cert221 cert224 cert221 cert224 cert225 cert225);
        let cert227 := (@_root_.Equiv.trans cert205 cert214 cert208 cert217 cert226);
        let cert96 := (@Schanuel.PathTransport.mirror cert91 (@Schanuel.Calibration.Site (@xarg1)) cert95);
        (@_root_.Equiv.trans cert205 cert208 (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert41)) (@xarg1)) cert227 cert96)) (@fun (xarg1 : ℕ) => let
          cert232 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert129)) (@xarg1));
        let cert208 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert70)) (@xarg1));
        let cert205 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert32)) (@xarg1));
        let cert214 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert72)) (@xarg1));
        let cert217 := (@_root_.Equiv.symm cert214 cert205 (@Schanuel.Pattern.zipEquiv ℕ cert13 cert16 cert23 cert23
          (inferInstance : Alphabet (Ix d ι → Line (band p R (f.n i)))) (inferInstance : Alphabet (Ix d ι → Line (band p R
          (f.n i)))) (@xarg1)));
        let cert221 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert84)) (@xarg1));
        let cert224 := (@Schanuel.Presentation.Frame.idx ℕ (@Schanuel.Presentation.Reg.toFrame ℕ
          (@Schanuel.Presentation.ThermalReg.toReg ℕ cert13 cert69)) (@xarg1));
        let cert225 := (@Schanuel.Calibration.Plan.readLabel (@p) cert50 (fun (n : ℕ) => (inferInstance : Alphabet (Ix d ι
          → Line (band p R n)))) cert55 cert65 (fun (n : ℕ) => (inferInstance : Nonempty (Ix d ι → Line (band p R n))))
          cert12 (@xarg1));
        let cert226 := (@_root_.Equiv.prodCongr cert221 cert224 cert221 cert224 cert225 cert225);
        let cert227 := (@_root_.Equiv.trans cert205 cert214 cert208 cert217 cert226);
        (@_root_.Equiv.trans cert232 cert232 cert208 (@Schanuel.Pattern.embedEquiv ℕ cert13 cert16 cert24 cert24 cert128
          cert128 cert195 (@xarg1)) cert227)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert32 cert70
          cert41 cert89 cert98 cert237 cert97 cert247 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert41
          cert41 cert97)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq ℕ cert13 cert129 cert129 cert70 cert197
          cert89 cert196 cert237 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf ℕ cert13 cert129 cert129 cert196)
          cert247) ?_))
    intros
    rfl
  travel s := by
    refine (hx.passage T size s).travel diskCalibration well (fun i s => (E i s).tailed) ?_ ?_
    · unfold breadth amount
      positivity
    · intro ε hε
      obtain ⟨r,h,t⟩ := hx.tail T ε hε
      exact ⟨r,h,t s⟩

end

public theorem Synchronization.of_estimates [DigitScale.Facts] [HasMarkedCover] [CauchyBound] [ShearLaws]
    (diskCalibration : DiskCalibration) (well : DiskReturn.PathReturns) : Synchronization := by
  constructor
  intro P d ι _ _ p f E Br A _ _ _ T N R η S F size
  choose x cap represents using
    fun s (r : Holonomy.Site P ι) => body_near (F s) size r
  let X : SiteStates f A P d ι (band p R) := fun i s t r => x s r i t
  have hx : X.Valid F := ⟨fun _ _ _ _ => cap .., fun _ _ _ ht => represents _ _ _ ht⟩
  exact ⟨X,hx,_,hx.contract T size diskCalibration well⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
