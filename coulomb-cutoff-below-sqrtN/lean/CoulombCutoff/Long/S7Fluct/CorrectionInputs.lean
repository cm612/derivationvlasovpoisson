module

public import CoulombCutoff.Long.S7Fluct.RepeatInputs
public import CoulombCutoff.Long.S4Pair.CapCentreAux
public import CoulombCutoff.Long.S4Pair.PairTotalAux
public import CoulombCutoff.Long.S3Shift.DetAux

/-!
# Fluctuation-specific correction estimates for rev3 §7

The change of velocity and reference probability are unchanged. Only the
observable is replaced by the adjoint test. The fixed-time concentration
and stopped-time remainder estimates are logically separate.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The context for the fluctuation primitives. In particular the measure still
uses the positive reference density, not the adjoint test. -/
noncomputable def fluctCtx (e : PairEnv) (b : ℝ → Phase → ℝ) : AvgCtx :=
  { e.ctx with ψ := vGrad b }

/-- For global measurability one may extend the test from an interior
time window. It is important not to assume regularity of the original
adjoint at arbitrary times outside the stated window. -/
noncomputable def fluctTimeClamp (T t : ℝ) : ℝ := max (-1/2) (min (T+1/2) t)

noncomputable def fluctClampedTest (T : ℝ) (b : ℝ → Phase → ℝ) : ℝ → Phase → ℝ :=
  fun t z => b (fluctTimeClamp T t) z

theorem fluctClampedTest_eq {T t : ℝ} (ht : t ∈ Icc (-1/2 : ℝ) (T+1/2))
    (b : ℝ → Phase → ℝ) : fluctClampedTest T b t = b t := by
  change b (fluctTimeClamp T t) = b t
  unfold fluctTimeClamp
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem fluctClamped_vGrad_continuous {T : ℝ} (hT : 0 < T) (b : ℝ → Phase → ℝ)
    (hj : ∀ t ∈ Ioo (-1 : ℝ) (T+1), ∀ z : Phase,
      ContinuousAt (fun p : ℝ × Phase => vGrad b p.1 p.2) (t,z)) :
    Continuous (fun p : ℝ × Phase => vGrad (fluctClampedTest T b) p.1 p.2) := by
  have hc : Continuous (fluctTimeClamp T) := by unfold fluctTimeClamp; fun_prop
  have hm (t : ℝ) : fluctTimeClamp T t ∈ Ioo (-1 : ℝ) (T+1) := by
    unfold fluctTimeClamp
    constructor
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))
  apply continuous_iff_continuousAt.2
  intro p
  change ContinuousAt (fun q : ℝ × Phase => vGrad b (fluctTimeClamp T q.1) q.2) p
  exact (hj _ (hm p.1) p.2).comp
    (f := fun q : ℝ × Phase => (fluctTimeClamp T q.1,q.2))
    ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt

/-- The weighted triangular pair primitive for the fluctuation. The geometry
and visibility weights are unchanged from Proposition 5. -/
noncomputable def fluctP0 (e : PairEnv) (b : ℝ → Phase → ℝ)
    (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (e.weight N t Z i * e.weight N t Z j *
      (fluctCtx e b).primPQ (e.Ktau N) N (tauLong e.β e.κ N) t (Z i) (Z j) +
    (1-e.weight N t Z i * e.weight N t Z j) *
      (fluctCtx e b).primPQ (e.Ktau N) N (mLong e.β e.κ N) t (Z i) (Z j))

/-- The full correction in the original variables, also in the cutoff transition. -/
noncomputable def fluctPfull (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ)
    (tl : ℝ → Config N → Config N) (t : ℝ) (Z : Config N) : ℝ :=
  fluctP0 e b N t (tl t Z) - T1fluct b t Z (tl t Z)

/-- The actual remainder for the fluctuation primitives. The geometric
B-row is unchanged; the gradients must be those of the new primitive. -/
noncomputable def fluctRlong (e : PairEnv) (b : ℝ → Phase → ℝ) (Cb : ℝ)
    (N : ℕ) (t : ℝ) (Z : Config N) (ev : Fin N → Pos) (G : Finset (Fin N)) : ℝ :=
  let l := mLong e.β e.κ N
  let P := (fluctCtx e b).primPQ (e.Ktau N) N l t
  let B := (fluctCtx e b).primBQ (e.Ktau N) N l t
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    if i ∈ G ∧ j ∈ G then 0 else
      |B (Z i) (Z j)| + ‖gradX P (Z i) (Z j)‖ * e.Bi Cb N t Z i +
        ‖gradV P (Z i) (Z j)‖ * ‖ev i‖

/-- The correlation row must use the fluctuation primitive, not the score. -/
noncomputable def fluctHDg (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (y y' : Phase) : ℝ≥0∞ :=
  (N : ℝ≥0∞) * ∫⁻ z, ‖gradV ((fluctCtx e b).primPQ (e.Ktau N) N (tauLong e.β e.κ N) t) y z‖ₑ * ‖gradV ((fluctCtx e b).primPQ (e.Ktau N) N (tauLong e.β e.κ N) t) y' z‖ₑ
    ∂(e.mu t)


/-- Row conditions for the fluctuation, with exactly the same geometric constraints. -/
def fluctIsRowGoodLong (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (Zn : Config N) (σ : ℝ)
    (𝒢 : Finset (Fin N)) : Prop :=
  (∀ i ∈ 𝒢, ∑ k ∈ Finset.univ.erase i, e.Vvis N t (Zn i) (Zn k) ≤ D0Long e.κ N) ∧
  (∀ k, ∑ i ∈ 𝒢.erase k, e.Vvis N t (Zn i) (Zn k) ≤ D0Long e.κ N) ∧
  (∀ i j, i ≠ j → 1 ≤ e.Zstar N t (Zn i) (Zn j) → i ∉ 𝒢 ∧ j ∉ 𝒢) ∧
  (∀ i ∈ 𝒢, ∑ i' ∈ 𝒢.erase i, fluctHDg e b N t (Zn i) (Zn i') ≤
    ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N)))

/-- `𝒢` is of maximal cardinality among the row-good sets (L1268-1269). -/
def fluctIsMaximalRowGood (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (Zn : Config N) (σ : ℝ)
    (𝒢 : Finset (Fin N)) : Prop :=
  fluctIsRowGoodLong e b N t Zn σ 𝒢 ∧ ∀ 𝒢' : Finset (Fin N), fluctIsRowGoodLong e b N t Zn σ 𝒢' →
    𝒢'.card ≤ 𝒢.card


/-- Once the fluctuation row conditions are measurable, the measurable
maximal selector is purely a finite selection argument. -/
theorem fluct_goodSet_maximal (e : PairEnv) (b : ℝ → Phase → ℝ) (N : ℕ) (σ : ℝ)
    (hmeas : ∀ S : Finset (Fin N), MeasurableSet {q : ℝ × Config N |
      fluctIsRowGoodLong e b N q.1 q.2 σ S}) :
    ∃ G : ℝ → Config N → Finset (Fin N),
      (∀ t Z, fluctIsMaximalRowGood e b N t Z σ (G t Z)) ∧
      ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ G q.1 q.2} := by
  classical
  let r : Finset (Fin N) → ℕ := fun S => (Fintype.equivFin (Finset (Fin N)) S : ℕ)
  have hr : Function.Injective r := fun a b h =>
    (Fintype.equivFin (Finset (Fin N))).injective (Fin.ext h)
  let Sel : ℝ × Config N → Finset (Fin N) → Prop := fun q S =>
    fluctIsMaximalRowGood e b N q.1 q.2 σ S ∧
      ∀ S', fluctIsMaximalRowGood e b N q.1 q.2 σ S' → r S ≤ r S'
  have hD0 : 0 ≤ D0Long e.κ N := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hex : ∀ q : ℝ × Config N, ∃ S, Sel q S := by
    intro q
    have hne : ∃ S, fluctIsRowGoodLong e b N q.1 q.2 σ S := by
      refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp
      exact fun _ => hD0
    obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun S : Finset (Fin N) => fluctIsRowGoodLong e b N q.1 q.2 σ S)
      (fun S => S.card) (by
        obtain ⟨S, hS⟩ := hne
        exact ⟨S, by simpa using hS⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₀ hmax
    have hM : ∃ S, fluctIsMaximalRowGood e b N q.1 q.2 σ S :=
      ⟨S₀, hS₀, fun S' hS' => hmax S' hS'⟩
    obtain ⟨S, hSM, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun S : Finset (Fin N) => fluctIsMaximalRowGood e b N q.1 q.2 σ S) r (by
        obtain ⟨S, hS⟩ := hM
        exact ⟨S, by simpa using hS⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSM hmin
    exact ⟨S, hSM, fun S' hS' => hmin S' hS'⟩
  have huniq : ∀ q S S', Sel q S → Sel q S' → S = S' := fun q S S' h h' =>
    hr (le_antisymm (h.2 S' h'.1) (h'.2 S h.1))
  refine ⟨fun t Z => Classical.choose (hex (t, Z)), fun t Z =>
    (Classical.choose_spec (hex (t, Z))).1, fun i => ?_⟩
  have hSelMeas : ∀ S, MeasurableSet {q : ℝ × Config N | Sel q S} := by
    intro S
    have hMax : ∀ S, MeasurableSet {q : ℝ × Config N | fluctIsMaximalRowGood e b N q.1 q.2 σ S} := by
      intro S
      have : {q : ℝ × Config N | fluctIsMaximalRowGood e b N q.1 q.2 σ S} =
          {q | fluctIsRowGoodLong e b N q.1 q.2 σ S} ∩
            ⋂ S', ({q | fluctIsRowGoodLong e b N q.1 q.2 σ S'}ᶜ ∪ {_q | S'.card ≤ S.card}) := by
        ext q; simp [fluctIsMaximalRowGood, imp_iff_not_or]
      rw [this]
      refine (hmeas S).inter (MeasurableSet.iInter fun S' => ?_)
      exact (hmeas S').compl.union (MeasurableSet.const _)
    have : {q : ℝ × Config N | Sel q S} =
        {q | fluctIsMaximalRowGood e b N q.1 q.2 σ S} ∩
          ⋂ S', ({q | fluctIsMaximalRowGood e b N q.1 q.2 σ S'}ᶜ ∪ {_q | r S ≤ r S'}) := by
      ext q; simp [Sel, imp_iff_not_or]
    rw [this]
    refine (hMax S).inter (MeasurableSet.iInter fun S' => ?_)
    exact (hMax S').compl.union (MeasurableSet.const _)
  have : {q : ℝ × Config N | i ∈ Classical.choose (hex (q.1, q.2))} =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => i ∈ S), {q | Sel q S} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h; exact ⟨_, h, Classical.choose_spec (hex (q.1, q.2))⟩
    · rintro ⟨S, hi, hSel⟩
      rw [huniq q _ S (Classical.choose_spec (hex (q.1, q.2))) hSel]; exact hi
  rw [this]
  exact Finset.measurableSet_biUnion _ fun S _ => hSelMeas S


/-- The Taylor remainder needs only the actual displacement, not the identity
with the uncapped shift row. Valid also in the transition region. -/
theorem fluct_T1_abs_le {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) (T+1)) {N : ℕ} (Z Y : Config N)
    (hx : ∀ i, (Y i).1 = (Z i).1) :
    |T1fluct b t Z Y| ≤ Λ * ∑ i, ‖(Y i).2 - (Z i).2‖ ^ 2 := by
  unfold T1fluct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let x := (Y i).1
  let v := (Y i).2
  let d := (Y i).2 - (Z i).2
  have hu : Differentiable ℝ (fun v : Pos => b t (x,v)) :=
    ((hb.contDiff t ht).differentiable (by norm_num)).comp ((differentiable_const (c := x)).prodMk differentiable_id)
  have hh := s3Det_log_taylor (u := fun v : Pos => b t (x,v)) hu
    (hb.nonneg_of_mem ht) v d (fun w => by
      have h := hb.norm_vGrad_sub_le_of_mem ht (x,w) (x,v)
      simpa only [vGrad, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _)] using h)
  have hZ : (x,v-d) = Z i := by
    apply Prod.ext
    · exact hx i
    · dsimp [v,d]; abel
  change |b t (Z i) - b t (x,v) + inner ℝ (gradient (fun u : Pos => b t (x,u)) v) d| ≤ _
  calc _ = |b t (x,v-d) - b t (x,v) + inner ℝ (gradient (fun u : Pos => b t (x,u)) v) d| := by rw [hZ]
       _ ≤ Λ * ‖d‖ ^ 2 := hh

/-- Both spatial slices of the velocity gradient have derivative norm at most
the original C² bound, including at configurations with unbounded velocity. -/
theorem fluct_vGrad_slice_bounds {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) (T+1)) (z : Phase) :
    ‖fderiv ℝ (fun v : Pos => vGrad b t (z.1,v)) z.2‖ ≤ Λ ∧
      ‖fderiv ℝ (fun x : Pos => vGrad b t (x,z.2)) z.1‖ ≤ Λ := by
  constructor
  · refine norm_fderiv_le_of_lip' ℝ (hb.nonneg_of_mem ht) (Eventually.of_forall fun v => ?_)
    have h := hb.norm_vGrad_sub_le_of_mem ht (z.1,v) z
    rw [show (z.1,v)-z = (0,v-z.2) from Prod.ext (sub_self _) rfl,
      Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h
    exact h
  · refine norm_fderiv_le_of_lip' ℝ (hb.nonneg_of_mem ht) (Eventually.of_forall fun x => ?_)
    have h := hb.norm_vGrad_sub_le_of_mem ht (x,z.2) z
    rw [show (x,z.2)-z = (x-z.1,0) from Prod.ext rfl (sub_self _),
      Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at h
    exact h

/-- Bound the material Taylor error by the same geometric quadratic rows used
for the score, with constant Λ instead of a subpower score bound. -/
theorem fluct_quad_abs_le {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) (T+1)) {N : ℕ} (Y : Config N) (dv ev : Fin N → Pos) :
    |quadFluct b t Y dv ev| ≤ Λ * ∑ i, (‖ev i‖ + ‖dv i‖) * ‖dv i‖ := by
  unfold quadFluct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hV,hX⟩ := fluct_vGrad_slice_bounds hb ht (Y i)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hv := (ContinuousLinearMap.le_opNorm
    (fderiv ℝ (fun v : Pos => vGrad b t ((Y i).1,v)) (Y i).2) (ev i)).trans
    (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have hx := (ContinuousLinearMap.le_opNorm
    (fderiv ℝ (fun x : Pos => vGrad b t (x,(Y i).2)) (Y i).1) (dv i)).trans
    (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add hv hx)) (norm_nonneg _)).trans_eq (by ring)

/-- In the material derivative difference the source cancels exactly because the
shift fixes positions; no score or probability measure is changed. -/
theorem fluct_deriv_difference_abs_le {ω T Λ : ℝ} {b f : ℝ → Phase → ℝ}
    (hb : AdjointC2b T Λ b) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) (T+1))
    {N : ℕ} (Kε : Pos → Pos) (Z Y : Config N)
    (hx : ∀ i, (Y i).1 = (Z i).1) :
    |fluctDerivLong ω f b Kε t Z - fluctDerivLong ω f b Kε t Y| ≤
      Λ * ∑ i, ‖(Y i).2 - (Z i).2‖ *
        ‖particleForce Kε Z i - selfField ω f t (Z i).1‖ := by
  have hF (i : Fin N) : particleForce Kε Y i = particleForce Kε Z i := by
    unfold particleForce
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx i,hx j]
  unfold fluctDerivLong
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hF i,hx i,sub_sub_sub_cancel_right,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := hb.norm_vGrad_sub_le_of_mem ht (Z i) (Y i)
  rw [show Z i - Y i = (0,(Z i).2-(Y i).2) from Prod.ext
    (sub_eq_zero.mpr (hx i).symm) rfl,Prod.norm_mk,norm_zero,
    max_eq_right (norm_nonneg _),norm_sub_rev (Z i).2 (Y i).2] at h
  exact (mul_le_mul_of_nonneg_right h
    (norm_nonneg (particleForce Kε Z i - selfField ω f t (Z i).1))).trans_eq (by ring)

/-- The extra projection terms of the adjoint test on each odd shell are O(r),
including the first spatial increment. No conditional velocity centring of
the adjoint test is assumed. -/
theorem fluct_shell_projections {n K : ℝ} (hn : 3 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → Phase → ℝ) (t : ℝ),
      (∀ z, g t z ≤ K * angleBr z.2 ^ (-n)) →
      (∀ z, ‖fderiv ℝ (g t) z‖ ≤ K * angleBr z.2 ^ (-n)) →
      Differentiable ℝ (g t) → (∀ z, 0 ≤ g t z) →
      IsProbabilityMeasure (vlasovMeasure g t) →
      ∀ (T Λ : ℝ) (b : ℝ → Phase → ℝ), AdjointC2b T Λ b →
      t ∈ Icc (-1 : ℝ) (T+1) →
      ∀ (Q : Pos → Pos) (A r : ℝ), 0 < r → 0 ≤ A → Continuous Q →
      (∀ x, ‖Q x‖ ≤ A/r^2) → (∀ x, 2*r < ‖x‖ → Q x = 0) →
      (∀ x, Q (-x) = -Q x) →
      (∀ z z', |UQ (vlasovMeasure g t) (vGrad b t) Q z z' -
        hQ (vGrad b t) Q z z'| ≤ C*Λ*A*r) ∧
      (∀ z z', |projSecond (vlasovMeasure g t) (hQ (vGrad b t) Q) z -
        projSecond (vlasovMeasure g t) (hQ (vGrad b t) Q) z'| ≤ C*Λ*A*r*‖z-z'‖) := by
  obtain ⟨Cm,hCm0,hCm⟩ := capAux_shell_mass (K := K) hn
  obtain ⟨Cp,hCp0,hCp⟩ := capAux_projSecond_lip (K := K) hn
  refine ⟨6*Cm+Cp,by positivity,?_⟩
  intro g t hgb hgd hgdiff hg0 hprob T Λ b hb ht Q A r hr hA hQc hQb hQ0 hodd
  let μ := vlasovMeasure g t
  haveI : IsProbabilityMeasure μ := hprob
  have hΛ := hb.nonneg_of_mem ht
  have hm := hCm g t hgb hprob Q A r hr hA hQc hQb hQ0
  have hm' (x : Pos) : ∫ w, ‖Q (w.1-x)‖ ∂μ ≤ Cm*A*r := by
    calc (∫ w, ‖Q (w.1-x)‖ ∂μ) = ∫ w, ‖Q (x-w.1)‖ ∂μ := by
           refine integral_congr_ae (Eventually.of_forall fun w => ?_)
           change ‖Q (w.1-x)‖ = ‖Q (x-w.1)‖
           rw [← neg_sub x w.1,hodd,norm_neg]
         _ ≤ Cm*A*r := hm x
  constructor
  · intro z z'
    have h := capAux_centring μ (hb.norm_vGrad_le_of_mem ht) hQc hQb hm hm' z z'
    calc _ ≤ 6*Λ*(Cm*A*r) := h
         _ = (6*Cm)*Λ*A*r := by ring
         _ ≤ _ := by gcongr <;> linarith
  · intro z z'
    exact (hCp g t hgb hgd hgdiff hg0 hprob (vGrad b t) Λ
      (continuous_vGrad_of_contDiff_two (hb.contDiff t ht)) (hb.norm_vGrad_le_of_mem ht)
      (hb.norm_vGrad_sub_le_of_mem ht) Q A r hr hA hQc hQb hQ0 z z').trans (by gcongr <;> linarith)

/-- For the two-body terms the characteristic calculation uses the physical
Vlasov field, not the mollified reference density. Only the centred primitive
uses the reference density. -/
theorem fluct_shell_two_body (e : PairEnv) {T Λ : ℝ}
    {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    {N : ℕ} (hN : 1 ≤ N) {t l L : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hL : 0 ≤ L) (hl : 0 < l) (hk : (L+1)*3*l ≤ 1/32)
    (hLip : ∀ s ∈ Icc (0 : ℝ) l, ∀ x y : Pos,
      ‖selfField e.ω e.f (t+s) x - selfField e.ω e.f (t+s) y‖ ≤ L*‖x-y‖)
    (hjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ z : Phase,
      ContinuousAt (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,z))
    {Q : Pos → Pos} {AQ LQ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hAQ : 0 ≤ AQ) (hLQ : 0 ≤ LQ) (hQc : Continuous Q)
    (hQb : ∀ x, ‖Q x‖ ≤ AQ/r^2) (hQ0 : ∀ x, 2*r < ‖x‖ → Q x = 0)
    (hQl : ∀ x y, ‖Q x-Q y‖ ≤ LQ/r^3*‖x-y‖) (z z' : Phase) :
    let c := fluctCtx e b
    (|c.primPUncQ Q N l t z z'| + l* |c.primBUncQ Q N l t z z'| ≤
      20*AQ*Λ*(16*(L+1)+2)^2/(N*r*angleBr (z.2-z'.2))) ∧
    (‖gradX (c.primPUncQ Q N l t) z z'‖ + l⁻¹*‖gradV (c.primPUncQ Q N l t) z z'‖ ≤
      16*(24*(L+1)+2)^2*(AQ+LQ)*Λ/(N*r^2)) ∧
    (r ≤ 2*l → ‖gradX (c.primPUncQ Q N l t) z z'‖ + l⁻¹*‖gradV (c.primPUncQ Q N l t) z z'‖ ≤
      16*(24*(L+1)+2)^2*(AQ+LQ)*Λ/(N*r^2*angleBr (z.2-z'.2))) := by
  let c : AvgCtx := { e.sctx with ψ := vGrad b }
  have hl1 : l < 1 := by nlinarith [mul_nonneg hL hl.le]
  have hmem : ∀ s ∈ Icc (0 : ℝ) l, t+s ∈ Icc (-1 : ℝ) (T+1) :=
    fun s hs => ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
  have hΛ := hb.nonneg_of_mem (hmem 0 ⟨le_rfl,hl.le⟩)
  have hψb := fun s hs => hb.norm_vGrad_le_of_mem (hmem s hs)
  have hψl := fun s hs => hb.norm_vGrad_sub_le_of_mem (hmem s hs)
  have hψc := cap_continuousOn_psi_path (c := c) hchar hjoint ht hl1
  have hP := capsP_gen (c := c) hchar hN hL hl (by nlinarith [mul_nonneg hL hl.le]) hLip hΛ hψb hψl
    hr (by linarith) hAQ (fun x _ => hQb x) hQ0 z z'
  have hG := capGrad_gen (c := c) hchar hN hL hl hk hLip hΛ hψb hψl hψc
    hr hr1 hQc hAQ hQb hQ0 hLQ hQl z z'
  exact ⟨hP,hG.1,hG.2⟩

/-- The centring cost integrates to O(l r / N) and is not computed using
conditional cancellation of the adjoint gradient. -/
theorem fluct_shell_primitive_centre {n K : ℝ} (hn : 3 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : PairEnv) (T Λ : ℝ) (b : ℝ → Phase → ℝ),
      AdjointC2b T Λ b → ∀ t ∈ Icc (0 : ℝ) T, ∀ l : ℝ, 0 < l → l < 1 →
      ∀ N : ℕ, 1 ≤ N →
      (∀ τ ∈ Icc (-1 : ℝ) (T+1), ∀ z, e.g τ z ≤ K*angleBr z.2^(-n)) →
      (∀ τ ∈ Icc (-1 : ℝ) (T+1), ∀ z, 0 ≤ e.g τ z) →
      (∀ τ ∈ Icc (-1 : ℝ) (T+1), IsProbabilityMeasure (vlasovMeasure e.g τ)) →
      Continuous (fun p : ℝ × Phase => e.g p.1 p.2) →
      IsVlasovCharacteristic e.ω e.f e.φ →
      (∀ τ ∈ Ioo (-1 : ℝ) (T+1), ∀ z : Phase,
        ContinuousAt (fun p : ℝ × Phase => vGrad b p.1 p.2) (τ,z)) →
      ∀ (Q : Pos → Pos) (A r : ℝ), 0 < r → 0 ≤ A → Continuous Q →
      (∀ x, ‖Q x‖ ≤ A/r^2) → (∀ x, 2*r < ‖x‖ → Q x = 0) →
      (∀ x, Q (-x) = -Q x) → ∀ z z',
      let c := fluctCtx e b
      |c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z'| +
      l* |c.primBQ Q N l t z z' - c.primBUncQ Q N l t z z'| ≤ C*Λ*A*l*r/N := by
  obtain ⟨Cm,hCm0,hCm⟩ := capAux_shell_mass (K := K) hn
  refine ⟨12*Cm,by positivity,?_⟩
  intro e T Λ b hb t ht l hl hl1 N hN hgb hg0 hprob hgc hchar hjoint Q A r hr hA hQc hQb hQ0 hodd z z'
  let c := fluctCtx e b
  let cf : AvgCtx := {e.sctx with ψ := vGrad b}
  have hpc : ∀ w, Continuous fun s => c.pathAt t s w :=
    fun w => capAux_continuous_path (c := cf) hchar t w
  have hψcPath : ∀ w, ContinuousOn (fun s => c.ψ (t+s) (c.pathAt t s w)) (Icc 0 l) :=
    fun w => cap_continuousOn_psi_path (c := cf) hchar hjoint ht hl1 w
  have iU := capAux_intervalIntegrable_Ukernel (c := c) hpc hgc hg0 hprob hjoint
    (fun τ hτ => hb.norm_vGrad_le_of_mem hτ) ht hl.le hl1 hQc hQb z z'
  have iG : IntervalIntegrable (fun s => hQ (c.ψ (t+s)) Q (c.pathAt t s z)
      (c.pathAt t s z')) volume 0 l := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl.le]
    exact ((hψcPath z).sub (hψcPath z')).inner
      (hQc.comp ((continuous_fst.comp (hpc z)).sub (continuous_fst.comp (hpc z')))).continuousOn
  have hUG : ∀ s ∈ uIoc (0 : ℝ) l,
      |c.Ukernel Q (t+s) (c.pathAt t s z) (c.pathAt t s z') -
        hQ (c.ψ (t+s)) Q (c.pathAt t s z) (c.pathAt t s z')| ≤ 6*Λ*(Cm*A*r) := by
    intro s hs
    rw [uIoc_of_le hl.le] at hs
    have hmem : t+s ∈ Icc (-1 : ℝ) (T+1) := ⟨by linarith [ht.1,hs.1],by linarith [ht.2,hs.2]⟩
    haveI := hprob _ hmem
    have hm := hCm e.g (t+s) (hgb _ hmem) (hprob _ hmem) Q A r hr hA hQc hQb hQ0
    have hm' (x : Pos) : ∫ w, ‖Q (w.1-x)‖ ∂(vlasovMeasure e.g (t+s)) ≤ Cm*A*r := by
      calc (∫ w, ‖Q (w.1-x)‖ ∂(vlasovMeasure e.g (t+s))) =
          ∫ w, ‖Q (x-w.1)‖ ∂(vlasovMeasure e.g (t+s)) := by
            refine integral_congr_ae (Eventually.of_forall fun w => ?_)
            change ‖Q (w.1-x)‖ = ‖Q (x-w.1)‖
            rw [← neg_sub x w.1,hodd,norm_neg]
           _ ≤ Cm*A*r := hm x
    exact capAux_centring (vlasovMeasure e.g (t+s)) (hb.norm_vGrad_le_of_mem hmem)
      hQc hQb hm hm' _ _
  exact (capCentre_gen hN hl iU iG hUG).trans_eq (by ring)

/-- The material derivative of the Taylor correction is controlled by the
actual shift and acceleration defects, without a condition on the absolute
velocity or on the inner region of the soft cutoff. -/
theorem fluct_T1_deriv_abs_le {ω T Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {N : ℕ} {Kε : Pos → Pos} (Φ : ℝ → Config N → Config N) (hΦ : IsParticleFlow Kε Φ)
    (Z₀ : Config N) (Zt : ℝ → Config N) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1))
    (hx : ∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1)
    (hZt : DifferentiableAt ℝ Zt t)
    (hψ : ∀ i, DifferentiableAt ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (t, Zt t i)) :
    let dv i := (Zt t i).2 - (Φ t Z₀ i).2
    let ev i := deriv (fun s => (Zt s i).2) t - selfField ω f t (Zt t i).1
    ∃ q : ℝ, HasDerivAt (fun s => T1fluct b s (Φ s Z₀) (Zt s)) q t ∧
      |q| ≤ Λ * ∑ i, (‖dv i‖ *
        ‖particleForce Kε (Φ t Z₀) i - selfField ω f t (Φ t Z₀ i).1‖ +
        (‖ev i‖ + ‖dv i‖) * ‖dv i‖) := by
  dsimp only
  refine ⟨_, fluct_taylor_identity hω hT hD hf h0 hb hbC Φ hΦ Z₀ Zt t ht hx hZt hψ, ?_⟩
  have ht' : t ∈ Icc (-1 : ℝ) (T+1) := Ioo_subset_Icc_self ht
  refine (abs_add_le _ _).trans ?_
  have h1 := fluct_deriv_difference_abs_le (ω := ω) (f := f) hbC ht' Kε (Φ t Z₀) (Zt t) hx.self_of_nhds
  have h2 := fluct_quad_abs_le hbC ht' (Zt t)
    (fun i => (Zt t i).2 - (Φ t Z₀ i).2)
    (fun i => deriv (fun s => (Zt s i).2) t - selfField ω f t (Zt t i).1)
  simpa only [Finset.sum_add_distrib,mul_add] using add_le_add h1 h2

/-- The fluctuation remainder is nonnegative independently of the observable. -/
theorem fluct_Rlong_nonneg (e : PairEnv) (b : ℝ → Phase → ℝ) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (N : ℕ) (t : ℝ) (Z : Config N) (ev : Fin N → Pos) (G : Finset (Fin N)) :
    0 ≤ fluctRlong e b Cb N t Z ev G := by
  have hε : 0 ≤ cutoffScale e.β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hm : 0 ≤ mLong e.β e.κ N := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hB : ∀ i, 0 ≤ e.Bi Cb N t Z i := fun i => by
    unfold PairEnv.Bi AvgCtx.bRow
    refine Finset.sum_nonneg fun k _ => ?_
    unfold AvgCtx.bPair
    refine mul_nonneg (div_nonneg hCb (Nat.cast_nonneg _)) ?_
    refine intervalIntegral.integral_nonneg hm fun s _ => ?_
    split_ifs
    · exact Real.rpow_nonneg (add_nonneg hε (norm_nonneg _)) _
    · exact le_refl _
  unfold fluctRlong
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_refl _
  · have := hB i
    positivity

/-- Uniform outer-kernel operator bound for the adjoint observable. Unlike the
score proof, no weighted Schur argument is needed: the adjoint gradient is
bounded. Orthogonal double centring is a contraction, even when the
conditional velocity integral of the adjoint gradient does not vanish. -/
theorem fluct_outer_opNorm {n K : ℝ} (hn : 3 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → Phase → ℝ) (t : ℝ), Continuous (g t) →
      (∀ z, 0 ≤ g t z) → (∀ z, g t z ≤ K * angleBr z.2 ^ (-n)) →
      IsProbabilityMeasure (vlasovMeasure g t) →
      ∀ (T Λ : ℝ) (b : ℝ → Phase → ℝ), AdjointC2b T Λ b →
      t ∈ Icc (-1 : ℝ) (T+1) →
      ∀ (Q : Pos → Pos) (τ D : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ D → Continuous Q →
      (∀ x, ‖x‖ ≤ τ → Q x = 0) → (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ D * (‖x‖ ^ 2)⁻¹) →
      (∀ x, Q (-x) = -Q x) →
      opNormL2 (vlasovMeasure g t) (UQ (vlasovMeasure g t) (vGrad b t) Q) ≤
        ENNReal.ofReal (C * Λ * D) := by
  obtain ⟨K₁,hK₁,hrows⟩ := pairtotal_kernel_rows (K := K) hn
  refine ⟨2*K₁,by positivity,?_⟩
  intro g t hgc hg0 hgb hprob T Λ b hb ht Q τ D hτ hτ1 hD hQc hQ0 hQ1 hodd
  let μ := vlasovMeasure g t
  let ψ := vGrad b t
  let H := hQ ψ Q
  haveI : IsProbabilityMeasure μ := hprob
  have hΛ := hb.nonneg_of_mem ht
  have hψc : Continuous ψ := continuous_vGrad_of_contDiff_two (hb.contDiff t ht)
  have hψb : ∀ z, ‖ψ z‖ ≤ Λ := hb.norm_vGrad_le_of_mem ht
  have hQb : ∀ x, ‖Q x‖ ≤ D / τ^2 := by
    intro x
    by_cases hx : ‖x‖ ≤ τ
    · rw [hQ0 x hx,norm_zero]; positivity
    · have hpos : 0 < ‖x‖ := hτ.trans (lt_of_not_ge hx)
      calc _ ≤ D * (‖x‖ ^ 2)⁻¹ := hQ1 x (lt_of_not_ge hx)
           _ ≤ D / τ^2 := by
             rw [← div_eq_mul_inv]
             exact div_le_div_of_nonneg_left hD (by positivity)
               (pow_le_pow_left₀ hτ.le (lt_of_not_ge hx).le 2)
  have hHm : Measurable (Function.uncurry H) := measurable_hQ ψ Q hψc.measurable hQc.measurable
  have hHb (z w : Phase) : |H z w| ≤ 2*Λ*‖Q (z.1-w.1)‖ := by
    unfold H hQ
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hψb z,hψb w])) (norm_nonneg _)
  have hQi (z : Phase) : Integrable (fun w : Phase => ‖Q (z.1-w.1)‖) μ :=
    Integrable.of_bound (hQc.comp (continuous_const.sub continuous_fst)).norm.aestronglyMeasurable
      (D/τ^2) (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hQb _)
  have hHi (z : Phase) : Integrable (H z) μ :=
    ((hQi z).const_mul (2*Λ)).mono' (hHm.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHb z w)
  let A := 2*K₁*Λ*D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrow (z : Phase) : ∫ w, |H z w| ∂μ ≤ A := by
    calc _ ≤ ∫ w, 2*Λ*‖Q (z.1-w.1)‖ ∂μ := integral_mono (hHi z).abs ((hQi z).const_mul _) (hHb z)
         _ ≤ A := by
           rw [integral_const_mul]
           exact (mul_le_mul_of_nonneg_left
             (hrows g t hgc hg0 hgb hprob Q τ D hτ hτ1 hD hQc.measurable hQ0 hQ1 z.1).1
             (by positivity)).trans_eq (by dsimp [A]; ring)
  have hsymm (z w : Phase) : H z w = H w z := hQ_symm ψ Q hodd z w
  have hcolI (w : Phase) : Integrable (fun z => H z w) μ :=
    (hHi w).congr (Eventually.of_forall fun z => hsymm w z)
  have hcol (w : Phase) : ∫ z, |H z w| ∂μ ≤ A := by simp only [hsymm _ w]; exact hrow w
  change opNormL2 μ (UQ μ ψ Q) ≤ ENNReal.ofReal A
  refine (pairtotal_opNorm_UQ_le μ hψc.measurable hψb hQc.measurable hQb).trans ?_
  change opNormL2 μ H ≤ _
  unfold opNormL2
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hF2 => ?_
  have h := eLpNorm_integral_operator_le_of_schur hHm hHi hcolI hrow hcol hF
  rw [← sq,Real.sqrt_sq hA] at h
  refine h.trans ?_
  calc _ ≤ ENNReal.ofReal A * 1 := by gcongr
       _ = _ := mul_one _

/-- All the GLZ data of the outer part of the fluctuation kernel. In
particular the row-square bound and the operator norm are independent of
the microscopic cutoff. -/
theorem fluct_outer_GLZ {n K : ℝ} (hn : 3 < n) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
      ∀ (g : ℝ → Phase → ℝ) (t : ℝ), Continuous (g t) →
      (∀ z, 0 ≤ g t z) → (∀ z, g t z ≤ K * angleBr z.2 ^ (-n)) →
      IsProbabilityMeasure (vlasovMeasure g t) →
      ∀ (T Λ : ℝ) (b : ℝ → Phase → ℝ), AdjointC2b T Λ b →
      t ∈ Icc (-1 : ℝ) (T+1) →
      ∀ (Q : Pos → Pos) (τ D : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ D → Continuous Q →
      (∀ x, ‖x‖ ≤ τ → Q x = 0) → (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ D * (‖x‖ ^ 2)⁻¹) →
      (∀ x, ‖Q x‖ ≤ D/τ^2) → (∀ x, Q (-x) = -Q x) →
      GLZBounds (vlasovMeasure g t) (UQ (vlasovMeasure g t) (vGrad b t) Q)
        (Real.sqrt (C * Λ^2 * D^2 / τ)) (C' * Λ * D)
        (Real.sqrt (C * Λ^2 * D^2 / τ)) (8 * Λ * D / τ^2) := by
  obtain ⟨K₁,hK₁,hrows⟩ := pairtotal_kernel_rows (K := K) hn
  obtain ⟨C',hC',hop⟩ := fluct_outer_opNorm (K := K) hn
  refine ⟨8*K₁+72*K₁^2,C',by positivity,hC',?_⟩
  intro g t hgc hg0 hgb hprob T Λ b hb ht Q τ D hτ hτ1 hD hQc hQ0 hQ1 hQb hodd
  let μ := vlasovMeasure g t
  let ψ := vGrad b t
  haveI : IsProbabilityMeasure μ := hprob
  have hΛ := hb.nonneg_of_mem ht
  have hψc : Continuous ψ := continuous_vGrad_of_contDiff_two (hb.contDiff t ht)
  have hψb : ∀ z, ‖ψ z‖ ≤ Λ := hb.norm_vGrad_le_of_mem ht
  have hr := hrows g t hgc hg0 hgb hprob Q τ D hτ hτ1 hD hQc.measurable hQ0 hQ1
  refine pairtotal_glz_of_bounds μ (UQ μ ψ Q)
    (measurable_UQ μ ψ Q hψc.measurable hQc.measurable)
    (UQ_symm μ ψ Q hodd)
    (fun z => UQ_integral_second μ ψ Q hψc.measurable hψb hQc.measurable hQb z)
    (by positivity) (by positivity) (fun z => ?_) (fun z w => ?_)
    (hop g t hgc hg0 hgb hprob T Λ b hb ht Q τ D hτ hτ1 hD hQc hQ0 hQ1 hodd)
  · refine (pairtotal_UQ_row_sq μ hψc.measurable hψb hQc.measurable hQb hodd
      (fun a => (hr a).1) (fun a => (hr a).2) z).trans ?_
    have h : 72 * Λ^2 * (D*K₁)^2 ≤ 72 * Λ^2 * (D*K₁)^2 / τ :=
      le_div_self (by positivity) hτ hτ1
    calc _ ≤ 8 * Λ^2 * (D^2*K₁/τ) + 72 * Λ^2 * (D*K₁)^2 / τ := add_le_add le_rfl h
         _ = _ := by ring
  · exact (UQ_abs_le μ hψb hQb z w).trans_eq (by ring)

/-- The outer-kernel data specialised to the actual long reference density and
cutoff, with constants chosen before the adjoint test and particle number. -/
theorem fluct_pairtotal_data_U {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (Λ : ℝ) :
    ∃ CU C : ℝ, 0 < CU ∧ 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
      PairSol ω T β c C₀ fin f φ N Kε → ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b →
      ∀ t ∈ Icc (0 : ℝ) T,
      let e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩
      GLZBounds (e.mu t) ((fluctCtx e b).Ukernel (fun x => e.Kε x - e.Ktau N x) t)
        (Real.sqrt (C / tauLong β κ N)) CU
        (Real.sqrt (C / tauLong β κ N)) (C / tauLong β κ N^2) := by
  obtain ⟨L,K,hL,hK,Cs,henv⟩ := capEnv_facts hD
  obtain ⟨C,C',hC,hC',h⟩ := fluct_outer_GLZ (K := K) hD.datum.n_gt
  obtain ⟨_,henvU⟩ := pairtotal_U_env hD
  let D := |C₀|+1
  let CU := C'* |Λ| * D+1
  let M := C*Λ^2*D^2+8* |Λ| * D
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hCU : 0 < CU := by dsimp [CU]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨CU,M,hCU,hM,?_⟩
  intro f φ N Kε hS b hb t ht
  obtain ⟨-,hgb,-,-,hgpos,-,-,-,hgc⟩ := henv f φ N Kε .score hS.toObs
  obtain ⟨hprob,-,-,hQc,hodd,hQb⟩ := henvU f φ N Kε .score hS.toObs t ht
  have htI : t ∈ Icc (-1 : ℝ) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hΛ := hb.nonneg_of_mem htI
  have hN : 1 ≤ N := by have := hS.two_le; omega
  have hτ := capAux_tauLong_pos β κ hN
  have hτ1 := capAux_tauLong_le_one hD.β_mem.1 hD.κ_mem.1 hN
  obtain ⟨hQ0,hQ1⟩ := pairtotal_Q_shell hD.profile hD.ω_mem
    (capAux_cutoffScale_pos β hN) hS.kernel hτ
  let g := referenceDensity ϕ Cg W fin φ N
  let e : PairEnv := ⟨ω,β,κ,χ,f,g,φ,Kε,.score⟩
  let Q : Pos → Pos := fun x => Kε x - kernelCut χ Kε (tauLong β κ N) x
  have hgc' : Continuous (g t) := Continuous.uncurry_left (f := g) t hgc
  have hGLZ := h g t hgc' (fun z => (hgpos t htI z).le) (hgb t htI) hprob
    T Λ b hb htI Q (tauLong β κ N) D hτ hτ1 hD0 hQc hQ0 hQ1 hQb hodd
  change GLZBounds (vlasovMeasure g t) (UQ (vlasovMeasure g t) (vGrad b t) Q) _ _ _ _
  -- Increasing the bounds does not change the kernel or its degeneracy.
  have hR : C*Λ^2*D^2 ≤ M := le_add_of_nonneg_right (by positivity)
  have hS' : 8*Λ*D ≤ M := by dsimp [M]; rw [abs_of_nonneg hΛ]; linarith [show 0 ≤ C*Λ^2*D^2 by positivity]
  have hB' : C'*Λ*D ≤ CU := by dsimp [CU]; rw [abs_of_nonneg hΛ]; linarith
  have hR' : Real.sqrt (C*Λ^2*D^2/tauLong β κ N) ≤ Real.sqrt (M/tauLong β κ N) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hR hτ.le)
  have hS'' : 8*Λ*D/tauLong β κ N^2 ≤ M/tauLong β κ N^2 :=
    div_le_div_of_nonneg_right hS' (by positivity)
  obtain ⟨hm,hs,hc,_,_,_,_,ha,hb',hc',hd⟩ := hGLZ
  exact ⟨hm,hs,hc,Real.sqrt_nonneg _,hCU.le,Real.sqrt_nonneg _,by positivity,
    ha.trans (ENNReal.ofReal_le_ofReal hR'),
    hb'.trans (ENNReal.ofReal_le_ofReal hB'),
    hc'.trans (ENNReal.ofReal_le_ofReal hR'),
    hd.trans (ENNReal.ofReal_le_ofReal hS'')⟩

/-- The outer term of the pair-total estimate for the adjoint observable:
the coefficient of A p is uniform in N and b, and the exceptional
probability is already exp(-2 A p), before taking the union with P,B. -/
theorem fluct_outer_tail {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
        PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
        ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b → ∀ t ∈ Icc (0 : ℝ) T,
        let e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩
        Measure.pi (fun _ : Fin N => e.mu t)
          {Z | C*A*pLong β κ N ≤ |(N : ℝ)⁻¹ * pairwiseSum
            ((fluctCtx e b).Ukernel (fun x => e.Kε x - e.Ktau N x) t) Z|} ≤
          ENNReal.ofReal (Real.exp (-(2*A*pLong β κ N))) := by
  obtain ⟨Cgl,hCgl,hglz⟩ := glz_tail_exp
  obtain ⟨CU,K,hCU,hK,hdata⟩ := fluct_pairtotal_data_U hD Λ
  have hκ := hD.κ_mem
  have hβ := hD.β_mem
  obtain ⟨ha0,ha1⟩ := aZero_bounds hβ
  have hκ4 : 0 < κ/4 := by linarith [hκ.1]
  set E := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  set C6 : ℝ := 8*E*Cgl*(CU+1) with hC6
  have hC6p : 0 < C6 := by positivity
  refine ⟨C6,hC6p,?_⟩
  intro A hA
  have hA0 : 0 < A := by linarith
  obtain ⟨N5,ev5⟩ := eventually_mul_lScale_rpow_le K (show (0 : ℝ) < 3*(κ/4) by linarith)
  obtain ⟨N6,ev6⟩ := eventually_mul_lScale_rpow_le (128*E^2*Cgl^2*A*K/C6^2)
    (show aExp β κ + gammaExp β κ + κ/4 < 42 by unfold aExp gammaExp; linarith [hβ.2,hκ.2])
  obtain ⟨N7,ev7⟩ := eventually_mul_lScale_rpow_le (16*E*Cgl*A*K/C6)
    (show aExp β κ + 2*gammaExp β κ + κ/4 < 42 by unfold aExp gammaExp; linarith [hβ.2,hκ.2])
  obtain ⟨N8,ev8⟩ := eventually_mul_lScale_rpow_le 2 (show (0 : ℝ) < aExp β κ by
    unfold aExp; linarith [hβ.1,hκ.1])
  refine ⟨max (max N5 N6) (max N7 N8),?_⟩
  intro f φ N Kε hS hN b hb t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN5,hN6⟩,hN7,hN8⟩ := hN
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set e : PairEnv := ⟨ω,β,κ,χ,f,referenceDensity ϕ Cg W fin φ N,φ,Kε,.score⟩ with he
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem,hD.T_pos,hD.β_mem,hD.c_pos,hD.κ_mem,hD.datum,hD.mollifier,hD.moll_const⟩
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol,hS.init,hS.disp,hS.char⟩
  haveI : IsProbabilityMeasure (e.mu t) := referenceDensity_isProbability hLD hLS hS.two_le ht
  set L := lScale N with hLdef
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL : 0 < L := by linarith
  set x := L^(κ/4) with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hL1 hκ4.le
  have hx : 0 < x := by linarith
  set p := pLong β κ N with hpdef
  set τ := tauLong β κ N with hτdef
  have hp : 0 < p := by rw [hpdef,pLong]; positivity
  have hτ : 0 < τ := capAux_tauLong_pos β κ hN1
  obtain ⟨hpτ,hpdτ,hN42,_⟩ := pairtotal_scales β κ hN1
  have hp2 : 2 ≤ p := by
    have := ev8 N hN8
    rwa [Real.rpow_zero,mul_one] at this
  have e5 := ev5 N hN5
  have e6 := ev6 N hN6
  have e7 := ev7 N hN7
  rw [Real.rpow_zero,mul_one] at e5
  have x5 : L^(3*(κ/4)) = x^3 := by
    rw [hxdef,← Real.rpow_mul_natCast hL.le]; congr 1; push_cast; ring
  have x6 : L^(aExp β κ + gammaExp β κ + κ/4) = p/τ*x := by
    rw [hpdτ,hxdef,← Real.rpow_add hL]
  have x7 : L^(aExp β κ + 2*gammaExp β κ + κ/4) = p/τ/τ*x := by
    rw [show aExp β κ + 2*gammaExp β κ + κ/4 =
      (aExp β κ + gammaExp β κ) - (-gammaExp β κ) + κ/4 by ring,
      Real.rpow_add hL,Real.rpow_sub hL,← hpdτ]
    rfl
  rw [x5] at e5
  rw [x6,← hN42] at e6
  rw [x7,← hN42] at e7
  have hτeq : τ = x^4/p := by rw [eq_div_iff hp.ne',mul_comm]; exact hpτ
  have hq : 2 ≤ 2*A*p := by
    have : (2 : ℝ)*1*2 ≤ 2*A*p :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hp2 (by norm_num) (by positivity)
    linarith
  obtain ⟨u1,u2,u3,u4⟩ := pairtotal_condsU hE0 hCgl hA hCU hK hp hτ hx hτeq e5 e6 e7
  have hKx : K ≤ K*x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hK
  have hR : K/τ ≤ K*x/τ := div_le_div_of_nonneg_right hKx hτ.le
  have hS' : K/τ^2 ≤ K*x/τ^2 := div_le_div_of_nonneg_right hKx (by positivity)
  have hsq : Real.sqrt (K/τ)^2 = K/τ := Real.sq_sqrt (by positivity)
  have dU := hdata f φ N Kε hS b hb t ht
  change Measure.pi (fun _ : Fin N => e.mu t) _ ≤ _
  unfold pairwiseSum
  refine hglz (e.mu t) _ dU N hN1 (2*A*p) hq (C6*A*p) (by positivity) ?_ u2 ?_ ?_
  · rw [hsq]; exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans u1
  · rw [hsq]; exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans u3
  · exact (mul_le_mul_of_nonneg_left hS' (by positivity)).trans u4

/-- The precise large-N interface for the fluctuation correction. The reference
measure and the stopping conditions are exactly those in the original theorem. -/
def FluctCorrectionEventually : Prop :=
  ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
  LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ,
  ∃ C c₁ k : ℝ, ∃ N₀ : ℝ → ℝ → ℝ → ℕ, ∃ cR CR : ℝ → ℝ → ℝ → ℝ, ∃ N₁ : ℕ,
    0 < c₁ ∧ (∀ B Cs D : ℝ, 0 < cR B Cs D) ∧ (∀ B Cs D : ℝ, 0 ≤ CR B Cs D) ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → N₁ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∃ P Q R : ℝ → Config N → ℝ,
        Measurable (Function.uncurry R) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, 0 ≤ R t Z ∧ |Q t Z| + R t Z ≤ (N : ℝ) ^ k) ∧
        (∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
              IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t ∧
              P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, Q r (Φ r Z₀)) ∧
        (∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → N₀ A C₁ C₂ ≤ N →
          ∃ G : Set (ℝ × Config N), MeasurableSet G ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              FluctCorrectionBad (referenceDensity ϕ Cg W fin φ N) b Kε P Q R β κ C c₁ A C₁ C₂ t ⊆
                Prod.mk t ⁻¹' G ∧
              Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (Prod.mk t ⁻¹' G) ≤
                ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))) ∧
        (∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D →
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
            initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
                (∀ t ∈ Set.Icc (0 : ℝ) ts,
                  logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
                  ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
                CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N <
                  ∫ t in (0 : ℝ)..ts, R t (Φ t Z₀)} ≤
              ENNReal.ofReal (CR B Cs D * (N : ℝ) ^ (-D)))

/-- The finitely many remaining N need no analytic estimates: with the
threshold enlarged, the zero correction suffices, as in Proposition 5. -/
theorem fluct_correction_of_eventually (h : FluctCorrectionEventually) : FluctCorrectionStatement := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  obtain ⟨C, c₁, k, N₀, cR, CR, N₁, hc₁, hcR, hCR, H⟩ :=
    h ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  refine ⟨C, c₁, max k 0, fun A C₁ C₂ => max (N₀ A C₁ C₂) N₁, cR, CR, hc₁, hcR, ?_⟩
  intro f φ hsol b hb hbC N hN Kε hK
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ k ≤ (N : ℝ) ^ max k 0 := Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
  by_cases hNb : N₁ ≤ N
  · obtain ⟨P, Q, R, hRm, hbd, hflow, hfix, hint⟩ := H f φ hsol b hb hbC N hN hNb Kε hK
    refine ⟨P, Q, R, hRm, fun t ht Z => ⟨(hbd t ht Z).1, (hbd t ht Z).2.trans hpow⟩, hflow,
      fun A hA C₁ C₂ hC₁ hN₀ => hfix A hA C₁ C₂ hC₁ ((le_max_left _ _).trans hN₀), hint⟩
  · push Not at hNb
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, measurable_const, ?_, ?_, ?_, ?_⟩
    · intro t _ Z
      simp only [le_refl, abs_zero, add_zero, true_and]
      positivity
    · intro Φ _
      refine Filter.Eventually.of_forall fun Z₀ s _ t _ => ⟨intervalIntegrable_const, ?_⟩
      simp
    · intro A _ C₁ C₂ _ hN₀
      exact absurd ((le_max_right _ _).trans hN₀) (not_le.mpr hNb)
    · intro B Cs D _ _ _ Φ _
      have hL : 0 < lScale N := by unfold lScale; positivity
      have hp : 0 < pLong β κ N := by unfold pLong; positivity
      have hE : {Z₀ : Config N | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (∀ t ∈ Set.Icc (0 : ℝ) ts,
            logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
            ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N <
            ∫ t in (0 : ℝ)..ts, (fun (_ : ℝ) (_ : Config N) => (0 : ℝ)) t (Φ t Z₀)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun Z₀ ⟨ts, _, _, hlt⟩ => ?_
        simp only [intervalIntegral.integral_zero] at hlt
        have : 0 ≤ CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N := by
          have := hCR B Cs D
          positivity
        linarith
      rw [hE, measure_empty]
      exact bot_le

end CoulombCutoff
