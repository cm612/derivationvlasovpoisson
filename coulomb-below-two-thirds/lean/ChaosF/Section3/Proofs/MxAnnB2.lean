module

public import ChaosF.Section3.Proofs.MxAnnB1
public import ChaosF.Section3.Proofs.MxPermB1

/-! # Part F, Section 3: the internal forces against the line test, sums over the sources (FILE MxAnnB2, prefix `mxob_`)

For an abstract profile `k` of one source with the four bounds of `mxob_Bounds` (constants `a, b, c, d`) and the count
of the supports: `mxob_Hg` (box bound of `H_g + W D³ g`), `mxob_DHg`, `mxob_spatial` (mean value along the segment). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma mxob_norm_sum {G ι : Type*} [NormedAddCommGroup G] (s : Finset ι) (f : ι → G) :
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f

lemma mxob_norm_sub {G : Type*} [NormedAddCommGroup G] (a b : G) : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b

/-- A filtered sum of terms bounded by `a * ind` is bounded by `a * Cnt`. -/
lemma mxob_sum_le {ι : Type*} (S S' : Finset ι) (hS : S' ⊆ S) (f ind : ι → ℝ) {a Cnt : ℝ} (ha : 0 ≤ a)
    (h0 : ∀ j, 0 ≤ ind j) (hf : ∀ j ∈ S', f j ≤ a * ind j) (hC : ∑ j ∈ S, ind j ≤ Cnt) :
    ∑ j ∈ S', f j ≤ a * Cnt := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ => h0 j).trans hC) ha

lemma mxob_Hg (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x v : Pos) (ind : Pos → Pos → ℝ) (h0 : ∀ a b, 0 ≤ ind a b)
    {a b W Cnt : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (h2 : ∀ y w : Pos, ‖mx_kH k y w‖ ≤ a * ind y w)
    (h3 : ∀ y w : Pos, ‖iteratedFDeriv ℝ 3 (fun w => k (y, w)) w‖ ≤ b * ind y w)
    (hC : ∑ j ∈ S, ind (x - X j u) (v - V j u) ≤ Cnt) :
    ‖Work.Hg (mx_fam S k τ X V) u x v‖ + W * ‖iteratedFDeriv ℝ 3 (fun v => mx_fam S k τ X V u (x, v)) v‖
      ≤ (a + W * b) * Cnt := by
  have e1 : ‖Work.Hg (mx_fam S k τ X V) u x v‖ ≤ a * Cnt := by
    rw [mx_fam_Hg S k hk τ X V u x v]
    refine (mxob_norm_sum (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _ _).trans ?_
    exact mxob_sum_le S _ (Finset.filter_subset _ _) _ (fun j => ind (x - X j u) (v - V j u)) ha
      (fun j => h0 _ _) (fun j _ => h2 _ _) hC
  have e2 : ‖iteratedFDeriv ℝ 3 (fun v => mx_fam S k τ X V u (x, v)) v‖ ≤ b * Cnt := by
    refine (mx_fam_D3 S k hk τ X V u x v).trans ?_
    exact mxob_sum_le S _ (Finset.filter_subset _ _) _ (fun j => ind (x - X j u) (v - V j u)) hb
      (fun j => h0 _ _) (fun j _ => h3 _ _) hC
  have := add_le_add e1 (mul_le_mul_of_nonneg_left e2 hW)
  refine this.trans (le_of_eq (by ring))

lemma mxob_DHg {T : ℝ} {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V V' : Fin N → ℝ → Pos}
    (hs : mx_Src T S J₀ X V V V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    {u : ℝ} (hu : u ∈ Ioo 0 T) (hnu : u ∉ J₀ ∪ S.image τ) (x v : Pos) (ind : Pos → Pos → ℝ)
    (h0 : ∀ a b, 0 ≤ ind a b) {b c CE Cnt : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hCE : 0 ≤ CE)
    (h3 : ∀ y w : Pos, ‖iteratedFDeriv ℝ 3 (fun w => k (y, w)) w‖ ≤ b * ind y w)
    (h4 : ∀ y w : Pos, ‖fderiv ℝ (fun x' => mx_kH k x' w) y w‖ ≤ c * ind y w)
    (hV' : ∀ j ∈ S, ‖V' j u‖ ≤ CE)
    (hC : ∑ j ∈ S, ind (x - X j u) (v - V j u) ≤ Cnt) :
    ‖Work.DHg (mx_fam S k τ X V) u x v‖ ≤ (c + b * CE) * Cnt := by
  rw [mx_fam_DHg hs k hk τ hu hnu x v]
  refine (mxob_norm_sum (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _ _).trans ?_
  refine mxob_sum_le S _ (Finset.filter_subset _ _) _ (fun j => ind (x - X j u) (v - V j u))
    (add_nonneg hc (mul_nonneg hb hCE)) (fun j => h0 _ _) (fun j hj => ?_) hC
  have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
  refine (mxob_norm_sub (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _ _).trans ?_
  have e2 : ‖fderiv ℝ (fun v => mx_kH k (x - X j u) v) (v - V j u) (V' j u)‖ ≤
      b * CE * ind (x - X j u) (v - V j u) := by
    have h := mxob_norm_fderiv3 (fun w => k (x - X j u, w)) (hk.comp (by fun_prop)) (v - V j u) (V' j u)
    refine h.trans ?_
    refine (mul_le_mul (h3 _ _) (hV' j hjS) (norm_nonneg _) (mul_nonneg hb (h0 _ _))).trans (le_of_eq (by ring))
  refine (add_le_add (h4 _ _) e2).trans (le_of_eq (by ring))

/-- The indicator of the line profile is measurable along a segment. -/
lemma mxob_ind_int (U B' hh : ℝ) (y d w : Pos) :
    IntervalIntegrable (fun s : ℝ => mxob_ind U B' hh (y + s • d) w) volume 0 1 := by
  have hsig : Continuous (fun s : ℝ => mx_sig (y + s • d) w) := by
    unfold mx_sig; fun_prop
  have hp : Continuous (fun s : ℝ => mx_p (y + s • d) w) := by
    unfold mx_p
    exact (by fun_prop : Continuous (fun s : ℝ => y + s • d)).sub (hsig.smul continuous_const)
  have hm : Measurable (fun s : ℝ => mxob_ind U B' hh (y + s • d) w) := by
    unfold mxob_ind
    refine Measurable.ite ?_ measurable_const measurable_const
    simp only [Set.ofPred_and]
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
    exact (measurableSet_le hp.norm.measurable measurable_const).inter
      ((measurableSet_le measurable_const hsig.measurable).inter
        (measurableSet_le hsig.measurable measurable_const))
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1:ℝ))) hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun s => ?_
  show ‖mxob_ind U B' hh (y + s • d) w‖ ≤ 1
  rw [Real.norm_of_nonneg (mxob_ind_nonneg _ _ _ _ _)]
  unfold mxob_ind; split_ifs <;> norm_num

/-- The mean value theorem in integral form for one source. -/
lemma mxob_mv (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (y d w F : Pos) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1) {K : ℝ}
    (h : ∀ s : ℝ, |fderiv ℝ (fun x' => mx_kA k x' w F) (y + s • d) d| ≤ K * g s) :
    |mx_kA k (y + d) w F - mx_kA k y w F| ≤ K * ∫ s in (0 : ℝ)..1, g s := by
  have e : (fun x' => mx_kA k x' w F) = fun x' => fderiv ℝ k (x', w) (0, F) := by
    funext x'
    exact mx_fd_snd (hk.differentiable (by simp)) x' w F
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x' => mx_kA k x' w F) := by
    rw [e]
    exact ((hk.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  have hder : ∀ s : ℝ, HasDerivAt (fun s => mx_kA k (y + s • d) w F)
      (fderiv ℝ (fun x' => mx_kA k x' w F) (y + s • d) d) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => y + s • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add y
    exact ((hcd.differentiable (by simp)) (y + s • d)).hasFDerivAt.comp_hasDerivAt s h1
  have hc : Continuous (fun s : ℝ => fderiv ℝ (fun x' => mx_kA k x' w F) (y + s • d) d) :=
    ((hcd.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hder s)
    (hc.intervalIntegrable 0 1)
  have e0 : mx_kA k (y + d) w F - mx_kA k y w F =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun x' => mx_kA k x' w F) (y + s • d) d := by
    rw [hint]; simp
  rw [e0, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun s _ => ?_) (hg.const_mul K)
  rw [Real.norm_eq_abs]
  exact h s

/-- The spatial difference of the velocity gradient of the family, paired with `F`. -/
lemma mxob_spatial (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x₁ x₂ v F : Pos) (U B' hh : ℝ) (hB : 0 < B') {e Cnt : ℝ} (he : 0 ≤ e)
    (h5 : ∀ y z w F : Pos, |fderiv ℝ (fun x' => mx_kA k x' w F) y z| ≤
      e * (‖z‖ / B') * ‖F‖ * mxob_ind U B' hh y w)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j ∈ S, mxob_ind U B' hh (x₂ + s • (x₁ - x₂) - X j u) (v - V j u) ≤ Cnt) :
    |(Work.Ag (mx_fam S k τ X V) u x₁ v - Work.Ag (mx_fam S k τ X V) u x₂ v) F| ≤
      e / B' * (‖x₁ - x₂‖ * ‖F‖) * Cnt := by
  set d : Pos := x₁ - x₂ with hd
  have hK : 0 ≤ e / B' * (‖d‖ * ‖F‖) :=
    mul_nonneg (div_nonneg he hB.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum : ∀ (t : Finset (Fin N)) (L : Fin N → (Pos →L[ℝ] ℝ)), (∑ j ∈ t, L j) F = ∑ j ∈ t, L j F :=
    fun t L => map_sum (ContinuousLinearMap.apply ℝ ℝ F) L t
  have e1 : (Work.Ag (mx_fam S k τ X V) u x₁ v - Work.Ag (mx_fam S k τ X V) u x₂ v) F =
      ∑ j ∈ S.filter (fun j => u < τ j),
        (mx_kA k (x₁ - X j u) (v - V j u) F - mx_kA k (x₂ - X j u) (v - V j u) F) := by
    rw [mxc_sub_apply, mx_fam_Ag_clm S k hk τ X V u x₁ v, mx_fam_Ag_clm S k hk τ X V u x₂ v, hsum, hsum,
      Finset.sum_sub_distrib]
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin N, |mx_kA k (x₁ - X j u) (v - V j u) F - mx_kA k (x₂ - X j u) (v - V j u) F| ≤
      e / B' * (‖d‖ * ‖F‖) *
        ∫ s in (0 : ℝ)..1, mxob_ind U B' hh ((x₂ - X j u) + s • d) (v - V j u) := by
    intro j
    have e2 : x₁ - X j u = (x₂ - X j u) + d := by rw [hd]; abel
    rw [e2]
    refine mxob_mv k hk _ d _ F _ (mxob_ind_int U B' hh _ _ _) (fun s => (h5 _ _ _ _).trans (le_of_eq ?_))
    ring
  have h0 : ∀ (j : Fin N), 0 ≤ ∫ s in (0 : ℝ)..1, mxob_ind U B' hh ((x₂ - X j u) + s • d) (v - V j u) :=
    fun j => intervalIntegral.integral_nonneg zero_le_one fun s _ => mxob_ind_nonneg _ _ _ _ _
  refine mxob_sum_le S _ (Finset.filter_subset _ _) _ _ hK h0 (fun j _ => hterm j) ?_
  have h := mxb_seg_sum S (fun _ => (1 : ℝ))
    (fun j s => mxob_ind U B' hh ((x₂ - X j u) + s • d) (v - V j u)) Cnt
    (fun j => mxob_ind_int U B' hh _ _ _) (fun s hs => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hC s hs)
      rw [one_mul, sub_add_eq_add_sub])
  simpa only [one_mul] using h

/-- The pair force: a nonnegative multiple of the direction, with the decay `μ`. -/
lemma mxob_force (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 ≤ c) (d : Pos) :
    ‖d‖ * ‖c • coreForce ζ ε d‖ ≤ 8 * (c / ε * Sparse.mu (‖d‖ / ε)) := by
  have hr : 0 ≤ ‖d‖ := norm_nonneg d
  have hsoft := coreForce_le_softened ζ hζ hε d
  rw [norm_smul, Real.norm_of_nonneg hc]
  have h2 : ‖d‖ * (8 / (ε + ‖d‖) ^ 2) ≤ 8 / (ε + ‖d‖) := by
    have h3 : 0 < ε + ‖d‖ := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h3]
    nlinarith [mul_nonneg hε.le h3.le]
  have e : 8 * (c / ε * Sparse.mu (‖d‖ / ε)) = c * (8 / (ε + ‖d‖)) := by
    unfold Sparse.mu
    have h3 : ε + ‖d‖ ≠ 0 := by positivity
    field_simp
  rw [e]
  have h4 := (mul_le_mul_of_nonneg_left hsoft hr).trans h2
  calc ‖d‖ * (c * ‖coreForce ζ ε d‖) = c * (‖d‖ * ‖coreForce ζ ε d‖) := by ring
    _ ≤ c * (8 / (ε + ‖d‖)) := mul_le_mul_of_nonneg_left h4 hc

end ChaosF.Proofs
