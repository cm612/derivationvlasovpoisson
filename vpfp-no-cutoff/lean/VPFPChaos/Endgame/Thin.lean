module

public import VPFPChaos.Endgame.DefsForce
public import VPFPChaos.Endgame.IidQ
public import VPFPChaos.Infra.Matching.ExpMoment
public import VPFPChaos.Hierarchy.FluxGeom
public import VPFPChaos.Hierarchy.FluxKernel
public import VPFPChaos.Hierarchy.Scales
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Deterministic bounds for the thinned force, used before
the conditional and unconditional exponential moment estimates. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped ENNReal
open VPFPChaos.Hierarchy (Qf rd Dd)

/-- The sharp far kernel is controlled by the corresponding Q row and
by the reciprocal square of the cutoff, including at singular marks. -/
theorem thin_KD_bounds (I : Interaction) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ x : Pos,
       ‖KD I (Dd N) x‖ ≤ C * Qf N (dper I.geom x) ∧
       ‖KD I (Dd N) x‖ ≤ C * (Dd N)^(-2 : ℝ) := by
  obtain ⟨C₀,hC₀,hK⟩ := kernel_bounds I
  refine ⟨C₀+1, by positivity, ?_⟩
  intro N hN x
  have hD : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hN) _
  have hQ : 0 ≤ Qf N (dper I.geom x) := Real.rpow_nonneg (hD.le.trans (le_max_right _ _)) _
  have hC : 0 ≤ C₀+1 := by positivity
  have hb : Qf N (dper I.geom x) ≤ (Dd N)^(-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hD (le_max_right _ _) (by norm_num)
  suffices h : ‖KD I (Dd N) x‖ ≤ (C₀+1)*Qf N (dper I.geom x) from
    ⟨h, h.trans (mul_le_mul_of_nonneg_left hb hC)⟩
  by_cases hx : Dd N ≤ dper I.geom x
  · have hn : x ∉ I.geom.periods := by
      intro hx'
      have h0 : dper I.geom x = 0 := Metric.infDist_zero_of_mem hx'
      linarith
    rw [KD, ite_eq_left hx, Qf, max_eq_left hx]
    exact (hK x hn).1.trans (mul_le_mul_of_nonneg_right (by linarith)
       (Real.rpow_nonneg (hD.le.trans hx) _))
  · rw [KD, ite_eq_right hx, norm_zero]
    exact mul_nonneg hC hQ

/-- A uniform bound for each normalized matrix entry, without a
truncation on the row and column sums. -/
theorem thin_Mmat_bound (I : Interaction) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (x x' : Fin N → Pos) (a : Fin N → Fin 3) (i j : Fin N),
      ‖Mmat I N (Dd N) x x' a i j‖ ≤ (N : ℝ)⁻¹ * (2*C*(Dd N)^(-2 : ℝ)) := by
  obtain ⟨C,hC,hK⟩ := thin_KD_bounds I
  refine ⟨C,hC,?_⟩
  intro N hN x x' a i j
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hD : 0 < Dd N := Real.rpow_pos_of_pos hN0 _
  have hDpow : 0 ≤ (Dd N)^(-2 : ℝ) := Real.rpow_nonneg hD.le _
  unfold Mmat
  split
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [(hK N hN (x i-x j)).2,(hK N hN (x i-x' j)).2])
  · rw [norm_zero]
    positivity

/-- The periodic distance satisfies the triangle inequality in both
geometries. Taking two nearest periods is legitimate since the period
set is closed and Euclidean position space is proper. -/
theorem thin_rd_triangle (G : Geometry) (x y z : Pos) :
    rd G x z ≤ rd G x y + rd G y z := by
  have hn : G.periods.Nonempty := ⟨0, Geometry.zero_mem_periods G⟩
  obtain ⟨a,ha,hax⟩ := (isClosed_periods G).exists_infDist_eq_dist hn (x-y)
  obtain ⟨b,hb,hby⟩ := (isClosed_periods G).exists_infDist_eq_dist hn (y-z)
  have hab : a+b ∈ G.periods := by
    have hneg : -b ∈ G.periods := by
      simpa using Geometry.sub_mem_periods G (Geometry.zero_mem_periods G) hb
    simpa using Geometry.sub_mem_periods G ha hneg
  unfold rd
  rw [hax,hby,dist_eq_norm,dist_eq_norm]
  calc
    _ ≤ dist (x-z) (a+b) := Metric.infDist_le_dist_of_mem hab
    _ = ‖((x-y)-a) + ((y-z)-b)‖ := by rw [dist_eq_norm]; congr 1; abel
    _ ≤ _ := norm_add_le _ _

/-- Bounds on the rows of the reference cloud control the row about
any center: a nearest reference mark changes the distance by at most
a factor two, and hence the Q weight by at most a factor four. -/
theorem thin_Q_recenter_on (G : Geometry) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Pos) (S : Finset (Fin N)) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i ∈ S, (N : ℝ)⁻¹ * ∑ j ∈ S, Qf N (rd G (x i) (x j)) ≤ A) (y : Pos) :
    (N : ℝ)⁻¹ * (∑ j ∈ S, Qf N (rd G y (x j))) ≤ 4*A := by
  classical
  have hD : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hN) _
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  by_cases hne : S.Nonempty
  swap
  · have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa [hs] using (show 0 ≤ 4*A by positivity)
  obtain ⟨i,his,hi⟩ := Finset.exists_min_image S (fun j => rd G y (x j)) hne
  have hdist (j : Fin N) (hj : j ∈ S) : rd G (x i) (x j) ≤ 2*rd G y (x j) := by
    have ht := thin_rd_triangle G (x i) y (x j)
    rw [VPFPChaos.Hierarchy.rd_comm G (x i) y] at ht
    linarith [hi j hj]
  have hq (j : Fin N) (hj : j ∈ S) : Qf N (rd G y (x j)) ≤ 4*Qf N (rd G (x i) (x j)) := by
    let r := max (rd G y (x j)) (Dd N)
    let s := max (rd G (x i) (x j)) (Dd N)
    have hr : 0 < r := hD.trans_le (le_max_right _ _)
    have hs : 0 < s := hD.trans_le (le_max_right _ _)
    have hrs : s ≤ 2*r := max_le
      ((hdist j hj).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (le_trans (show Dd N ≤ r from le_max_right _ _) (by linarith [hr]))
    change r^(-2 : ℝ) ≤ 4*s^(-2 : ℝ)
    rw [Real.rpow_neg hr.le, Real.rpow_two, Real.rpow_neg hs.le, Real.rpow_two]
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos hr) (sq_pos_of_pos hs)).2
    nlinarith [pow_le_pow_left₀ hs.le hrs 2]
  have hm := Finset.sum_le_sum (s := S) (fun j hj => hq j hj)
  rw [← Finset.mul_sum] at hm
  calc
    _ ≤ (N : ℝ)⁻¹ * (4 * ∑ j ∈ S, Qf N (rd G (x i) (x j))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 4 * ((N : ℝ)⁻¹ * ∑ j ∈ S, Qf N (rd G (x i) (x j))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA i his) (by norm_num)

/-- An admissible label assignment has uniformly bounded row and column
sums if the active cloud and the reference cloud pass their Q tests. -/
theorem thin_GoodM_of_Q (I : Interaction) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (x x' : Fin N → Pos) (J : Finset (Fin N))
      (a : Fin N → Fin 3) {A₁ A₀ : ℝ}, 0 ≤ A₁ → 0 ≤ A₀ →
      (∀ i, a i = 0 ∨ a i = 1 → i ∈ J) →
      (∀ i ∈ J, (N : ℝ)⁻¹ * ∑ j ∈ J, Qf N (rd I.geom (x i) (x j)) ≤ A₁) →
      (∀ i, QiP I.geom N x' i ≤ A₀) →
      GoodM I N (Dd N) (5*C*(A₁+A₀)) x x' a := by
  classical
  obtain ⟨C,hC,hK⟩ := thin_KD_bounds I
  refine ⟨C,hC,?_⟩
  intro N hN x x' J a A₁ A₀ hA₁ hA₀ ha hr hr'
  let p := (N : ℝ)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq (u v : Pos) : 0 ≤ Qf N (rd I.geom u v) := by
    have hd : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hN) _
    exact Real.rpow_nonneg (hd.le.trans (le_max_right _ _)) _
  have hq' (u : Pos) : p * ∑ j ∈ J, Qf N (rd I.geom u (x' j)) ≤ 4*A₀ := by
    have hs := thin_Q_recenter_on I.geom hN x' Finset.univ A₀ hA₀ (fun k _ => hr' k) u
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => hq _ _) hp).trans hs
  have hK' (u v : Pos) : ‖KD I (Dd N) (u-v)‖ ≤ C*Qf N (rd I.geom u v) :=
    (hK N hN (u-v)).1
  have hsingle (i j : Fin N) (h : a i = 0 ∧ a j = 1) :
      ‖Mmat I N (Dd N) x x' a i j‖ ≤
        p*C*(Qf N (rd I.geom (x i) (x j)) + Qf N (rd I.geom (x i) (x' j))) := by
    rw [Mmat, ite_eq_left h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp)
    rw [mul_assoc]
    simpa only [mul_add] using
      (mul_le_mul_of_nonneg_left (add_le_add (hK' (x i) (x j)) (hK' (x i) (x' j))) hp)
  have hnon : 0 ≤ 5*C*(A₁+A₀) := by positivity
  constructor
  · intro i
    by_cases hi : a i = 0
    · have hb (j : Fin N) : ‖Mmat I N (Dd N) x x' a i j‖ ≤
          (if j ∈ J then p*C*(Qf N (rd I.geom (x i) (x j)) +
            Qf N (rd I.geom (x i) (x' j))) else 0) := by
        by_cases hj : a j = 1
        · simpa only [ite_eq_left (ha j (Or.inr hj))] using hsingle i j ⟨hi,hj⟩
        · rw [Mmat, ite_eq_right (fun h : a i = 0 ∧ a j = 1 => hj h.2), norm_zero]
          split
          · exact mul_nonneg (mul_nonneg hp hC.le) (add_nonneg (hq _ _) (hq _ _))
          · exact le_rfl
      have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_add_distrib] at H
      refine H.trans ?_
      have Hr := add_le_add (hr i (ha i (Or.inl hi))) (hq' (x i))
      calc
        _ = C*(p * (∑ j ∈ J, Qf N (rd I.geom (x i) (x j))) +
              p * (∑ j ∈ J, Qf N (rd I.geom (x i) (x' j)))) := by ring
        _ ≤ C*(A₁+4*A₀) := mul_le_mul_of_nonneg_left Hr hC.le
        _ ≤ _ := by nlinarith [mul_nonneg hC.le hA₁, mul_nonneg hC.le hA₀]
    · have h0 (j : Fin N) : ‖Mmat I N (Dd N) x x' a i j‖ = 0 := by
        rw [Mmat, ite_eq_right (fun h : a i = 0 ∧ a j = 1 => hi h.1), norm_zero]
      rw [show (∑ j, ‖Mmat I N (Dd N) x x' a i j‖) = 0 by simp only [h0,Finset.sum_const_zero]]
      exact hnon
  · intro j
    by_cases hj : a j = 1
    · have hb (i : Fin N) : ‖Mmat I N (Dd N) x x' a i j‖ ≤
          (if i ∈ J then p*C*(Qf N (rd I.geom (x j) (x i)) +
            Qf N (rd I.geom (x' j) (x i))) else 0) := by
        by_cases hi : a i = 0
        · simpa only [ite_eq_left (ha i (Or.inl hi)),
            VPFPChaos.Hierarchy.rd_comm I.geom (x j) (x i),
            VPFPChaos.Hierarchy.rd_comm I.geom (x' j) (x i)] using hsingle i j ⟨hi,hj⟩
        · rw [Mmat, ite_eq_right (fun h : a i = 0 ∧ a j = 1 => hi h.1), norm_zero]
          split
          · exact mul_nonneg (mul_nonneg hp hC.le) (add_nonneg (hq _ _) (hq _ _))
          · exact le_rfl
      have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_add_distrib] at H
      refine H.trans ?_
      have Hc := add_le_add (hr j (ha j (Or.inr hj)))
        (thin_Q_recenter_on I.geom hN x J A₁ hA₁ hr (x' j))
      -- Both summands for this column are evaluated against the active set.
      have h4 : C*(A₁+4*A₁) ≤ 5*C*(A₁+A₀) := by nlinarith [mul_nonneg hC.le hA₀]
      calc
        _ = C*(p * (∑ i ∈ J, Qf N (rd I.geom (x j) (x i))) +
              p * (∑ i ∈ J, Qf N (rd I.geom (x' j) (x i)))) := by ring
        _ ≤ C*(A₁+4*A₁) := mul_le_mul_of_nonneg_left Hc hC.le
        _ ≤ _ := h4
    · have h0 (i : Fin N) : ‖Mmat I N (Dd N) x x' a i j‖ = 0 := by
        rw [Mmat, ite_eq_right (fun h : a i = 0 ∧ a j = 1 => hj h.2), norm_zero]
      rw [show (∑ i, ‖Mmat I N (Dd N) x x' a i j‖) = 0 by simp only [h0,Finset.sum_const_zero]]
      exact hnon

/-- Given the active labels, assignments are unchanged on active labels
and deterministically equal to `2` on all other labels. -/
noncomputable def thinLawOn {N : ℕ} (J : Finset (Fin N)) : Measure (Fin N → Fin 3) :=
  Measure.pi fun i => if i ∈ J then assignLaw else Measure.dirac 2

/-- The active-label measure is a probability, including for an empty active set. -/
instance thinLawOn_probability {N : ℕ} (J : Finset (Fin N)) : IsProbabilityMeasure (thinLawOn J) := by
  unfold thinLawOn
  have (i : Fin N) : IsProbabilityMeasure (if i ∈ J then assignLaw else Measure.dirac 2) := by
    split <;> infer_instance
  infer_instance

/-- The finite conditional assignment law has the advertised atomwise
likelihood factor on the support of the conditioning. -/
theorem thinLawOn_singleton {N : ℕ} (J : Finset (Fin N)) (a : Fin N → Fin 3) :
    thinLawOn J {a} =
       if (∀ i ∉ J, a i = 2) then (2 : ℝ≥0∞)^Jᶜ.card * thinLaw N {a} else 0 := by
  classical
  have (i : Fin N) : IsProbabilityMeasure (if i ∈ J then assignLaw else Measure.dirac 2) := by
    split <;> infer_instance
  have htwo : assignLaw {(2 : Fin 3)} = 2⁻¹ := by
    norm_num [assignLaw, add_apply, smul_apply, Measure.dirac_apply]
  rw [thinLawOn, thinLaw, Measure.pi_singleton, Measure.pi_singleton]
  by_cases h : ∀ i ∉ J, a i = 2
  · rw [ite_eq_left h]
    have ht (i : Fin N) : (if i ∈ J then assignLaw else Measure.dirac 2) {a i} =
        (if i ∈ J then 1 else (2 : ℝ≥0∞)) * assignLaw {a i} := by
      by_cases hi : i ∈ J
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right hi, h i hi, htwo, Measure.dirac_apply]
        simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
    simp_rw [ht, Finset.prod_mul_distrib]
    congr 1
    calc
      (∏ i : Fin N, if i ∈ J then 1 else (2 : ℝ≥0∞)) =
          ∏ i ∈ Jᶜ, (2 : ℝ≥0∞) := by
        have H : Finset.univ.filter (fun i : Fin N => i ∉ J) = Jᶜ := by ext i; simp
        rw [← H, Finset.prod_filter]
        congr 1
        funext i
        by_cases hi : i ∈ J <;> simp [hi]
      _ = _ := Finset.prod_const _
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hai⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ite_eq_right hi, Measure.dirac_apply]
    simp [Ne.symm hai]

/-- The normalized signed difference of the far forces, in the
three-variable form used by the matching lemma. -/
noncomputable def thinDiff (I : Interaction) (N : ℕ) (D : ℝ) (x y y' : Pos) : Pos :=
  (N : ℝ)⁻¹ • (KD I D (x-y) - KD I D (x-y'))

/-- The signed difference is jointly measurable in the three marks. -/
theorem thinDiff_measurable (I : Interaction) (N : ℕ) (D : ℝ) :
    Measurable (fun p : Pos × Pos × Pos => thinDiff I N D p.1 p.2.1 p.2.2) := by
  have hx : Measurable (fun p : Pos × Pos × Pos => p.1) := measurable_fst
  have hy : Measurable (fun p : Pos × Pos × Pos => p.2.1) := measurable_fst.comp measurable_snd
  have hz : Measurable (fun p : Pos × Pos × Pos => p.2.2) := measurable_snd.comp measurable_snd
  exact (show Measurable (fun _ : Pos × Pos × Pos => (N : ℝ)⁻¹) from measurable_const).smul
    (((measurable_KD I D).comp (hx.sub hy)).sub ((measurable_KD I D).comp (hx.sub hz)))

/-- Swapping the two partner marks reverses the signed force. -/
theorem thinDiff_antisymm (I : Interaction) (N : ℕ) (D : ℝ) (x y y' : Pos) :
    thinDiff I N D x y' y = -thinDiff I N D x y y' := by
  rw [thinDiff, thinDiff, ← smul_neg, neg_sub]

/-- The good event in the force formulation and the matching
formulation agree pointwise for every assignment. -/
theorem thin_goodSet_iff (I : Interaction) {N : ℕ} {D A : ℝ} (hA : 0 ≤ A)
    (a : Fin N → Fin 3) (z : Fin N → Pos × Pos) :
    z ∈ goodSet (thinDiff I N D) (Finset.univ.filter (fun i => a i = 0))
      (Finset.univ.filter (fun i => a i = 1)) A ↔
    GoodM I N D A (fun i => (z i).1) (fun i => (z i).2) a := by
  classical
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  have hr (i : Fin N) :
      (∑ j, ‖Mmat I N D x y a i j‖) =
        if a i = 0 then ∑ j ∈ Finset.univ.filter (fun k => a k = 1), ‖Dz (thinDiff I N D) i j z‖ else 0 := by
    by_cases hi : a i = 0
    · rw [ite_eq_left hi, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : a j = 1 <;> simp [Mmat,thinDiff,Dz,hi,hj,x,y]
    · rw [ite_eq_right hi]
      simp [Mmat,hi]
  have hc (j : Fin N) :
      (∑ i, ‖Mmat I N D x y a i j‖) =
        if a j = 1 then ∑ i ∈ Finset.univ.filter (fun k => a k = 0), ‖Dz (thinDiff I N D) i j z‖ else 0 := by
    by_cases hj : a j = 1
    · rw [ite_eq_left hj, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0 <;> simp [Mmat,thinDiff,Dz,hi,hj,x,y]
    · rw [ite_eq_right hj]
      simp [Mmat,hj]
  constructor
  · rintro ⟨hR,hC⟩
    change (∀ i, ∑ j, ‖Mmat I N D x y a i j‖ ≤ A) ∧
      (∀ j, ∑ i, ‖Mmat I N D x y a i j‖ ≤ A)
    refine ⟨fun i => ?_,fun j => ?_⟩
    · rw [hr]
      split
      · exact hR i (by simp [*])
      · exact hA
    · rw [hc]
      split
      · exact hC j (by simp [*])
      · exact hA
  · rintro ⟨hR,hC⟩
    refine ⟨fun i hi => ?_,fun j hj => ?_⟩
    · exact (hr i ▸ hR i).trans_eq (by simp) |> fun h => by simpa [(Finset.mem_filter.mp hi).2] using h
    · exact (hc j ▸ hC j).trans_eq (by simp) |> fun h => by simpa [(Finset.mem_filter.mp hj).2] using h

/-- The squared row norm in the force formulation agrees with the
matching formulation restricted to these labels. -/
theorem thin_Mone_eq_matching (I : Interaction) {N : ℕ} {D : ℝ} (a : Fin N → Fin 3) (z : Fin N → Pos × Pos) :
    (∑ i, ‖Mone I N D (fun j => (z j).1) (fun j => (z j).2) a i‖^2) =
      ∑ i ∈ Finset.univ.filter (fun j => a j = 0),
        ‖∑ j ∈ Finset.univ.filter (fun k => a k = 1), Dz (thinDiff I N D) i j z‖^2 := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = 0
  · rw [ite_eq_left hi]
    congr 2
    unfold Mone
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = 1 <;> simp [Mmat,thinDiff,Dz,hi,hj]
  · simp [Mone,Mmat,hi]

/-- Conditioning on the active assignments costs at most the reciprocal
of their event probability. -/
theorem thinLawOn_le {N : ℕ} (J : Finset (Fin N)) :
    thinLawOn J ≤ ((2 : ℝ≥0∞)^Jᶜ.card) • thinLaw N := by
  classical
  refine Measure.le_iff.2 fun s _ => ?_
  let F : Finset (Fin N → Fin 3) := s.toFinite.toFinset
  have hF : (F : Set (Fin N → Fin 3)) = s := s.toFinite.coe_toFinset
  rw [← hF, ← sum_measure_singleton, ← sum_measure_singleton]
  apply Finset.sum_le_sum
  intro a _
  rw [thinLawOn_singleton, smul_apply]
  split <;> simp

open Classical in
/-- Match a fixed assignment with the normalization of the established
signed matching estimate. The remaining input is the sum of the
squared, normalized pair integrals. -/
theorem thin_fixed_assignment (I : Interaction) {N : ℕ} {D B A q C : ℝ}
    (ρ : Measure Pos) [IsProbabilityMeasure ρ] (a : Fin N → Fin 3)
    (hB0 : 0 ≤ B) (hB : ∀ x y y', ‖thinDiff I N D x y y'‖ ≤ B)
    (hA : 0 < A) (hBA : B*A ≤ 1/2) (hq : 0 ≤ q)
    (hq4 : q ≤ 1/4) (hqA : q ≤ 1/(4*A^2))
    (hC : (∑ i ∈ Finset.univ.filter (fun i => a i = 0),
      ∑ j ∈ Finset.univ.filter (fun j => a j = 1),
        ∫ z, ‖Dz (thinDiff I N D) i j z‖^2 ∂(Measure.pi fun _ : Fin N => ρ.prod ρ)) ≤ C) :
    (∫ p : (Fin N → Pos) × (Fin N → Pos),
      Real.exp (q * (if GoodM I N D A p.1 p.2 a then 1 else 0) *
         ∑ i, ‖Mone I N D p.1 p.2 a i‖^2)
      ∂((Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N => ρ))) ≤ Real.exp C := by
  classical
  let S₁ := Finset.univ.filter (fun i => a i = 0)
  let S₂ := Finset.univ.filter (fun j => a j = 1)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr (fun j h₁ h₂ => by
    have h₀ : a j = 0 := (Finset.mem_filter.mp h₁).2
    have h₁' : a j = 1 := (Finset.mem_filter.mp h₂).2
    exact (by decide : (0 : Fin 3) ≠ 1) (h₀.symm.trans h₁'))
  let U := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N)
  have hU := measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N)
    (fun _ => ρ) (fun _ => ρ)
  let H := fun p : (Fin N → Pos) × (Fin N → Pos) =>
    Real.exp (q * (if GoodM I N D A p.1 p.2 a then 1 else 0) *
        ∑ i, ‖Mone I N D p.1 p.2 a i‖^2)
  change (∫ p, H p ∂_) ≤ _
  rw [← hU.integral_comp' H]
  have hpt (z : Fin N → Pos × Pos) :
      H (U z) = Real.exp (q * (goodSet (thinDiff I N D) S₁ S₂ A).indicator
        (fun _ => (1 : ℝ)) z * ∑ i ∈ S₁, ‖∑ j ∈ S₂, Dz (thinDiff I N D) i j z‖^2) := by
    change Real.exp (q * (if GoodM I N D A (fun j => (z j).1) (fun j => (z j).2) a then 1 else 0)
      * ∑ i, ‖Mone I N D (fun j => (z j).1) (fun j => (z j).2) a i‖^2) = _
    rw [thin_Mone_eq_matching]
    by_cases hz : z ∈ goodSet (thinDiff I N D) S₁ S₂ A
    · rw [indicator_of_mem hz, ite_eq_left ((thin_goodSet_iff I hA.le a z).1 hz)]
    · rw [indicator_of_notMem hz, ite_eq_right (fun h => hz ((thin_goodSet_iff I hA.le a z).2 h))]
  change (∫ z : Fin N → Pos × Pos, H (U z) ∂(Measure.pi fun _ : Fin N => ρ.prod ρ)) ≤ _
  simp_rw [hpt]
  exact (exp_moment_bound ρ S₁ S₂ hdisj (thinDiff I N D) (thinDiff_measurable I N D)
    (thinDiff_antisymm I N D) hB0 hB hA hBA hq hq4 hqA).trans (Real.exp_le_exp.mpr hC)

/-- Uniform volume integral of the square of the capped Coulomb row.
Layer cake in inverse-radius coordinates avoids a periodic convolution. -/
theorem thin_capped_row_lintegral (G : Geometry) {D : ℝ} (hD : 0 < D) (x : Pos) :
    (∫⁻ y in G.cell, ENNReal.ofReal ((max (rd G x y) D)⁻¹ ^ (4 : ℕ))) ≤
      (4 * volume (Metric.ball (0 : Pos) 1)) * ENNReal.ofReal D⁻¹ := by
  let f := fun y : Pos => (max (rd G x y) D)⁻¹
  let g := fun t : ℝ => 4 * t^3
  let μ := (volume : Measure Pos).restrict G.cell
  have hf : Measurable f := (((VPFPChaos.Hierarchy.rd_continuous G).comp
    (continuous_const.prodMk continuous_id)).max continuous_const).measurable.inv
  have hf0 (y : Pos) : 0 ≤ f y := inv_nonneg.mpr (hD.le.trans (le_max_right _ _))
  have hfD (y : Pos) : f y ≤ D⁻¹ := inv_anti₀ hD (le_max_right _ _)
  have hg : Continuous g := continuous_const.mul (continuous_id.pow _)
  have hg0 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g t := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with t ht
    exact mul_nonneg (by norm_num) (pow_nonneg ht.le _)
  have hig (y : Pos) : (∫ t in 0..f y, g t) = (f y)^4 := by
    simp only [g, intervalIntegral.integral_const_mul, integral_pow]
    ring
  change (∫⁻ y, ENNReal.ofReal ((f y)^4) ∂μ) ≤ _
  simp_rw [← hig]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hf0)
    hf.aemeasurable (fun t _ => hg.intervalIntegrable 0 t) hg0]
  let c : ℝ≥0∞ := 4 * volume (Metric.ball (0 : Pos) 1)
  have hpt (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      μ {y | t < f y} * ENNReal.ofReal (g t) ≤ (Ioo 0 D⁻¹).indicator (fun _ : ℝ => c) t := by
    have ht' : 0 < t := ht
    by_cases hcut : t < D⁻¹
    · rw [indicator_of_mem (show t ∈ Ioo 0 D⁻¹ from ⟨ht,hcut⟩)]
      have hs : {y | t < f y} ⊆ {y | rd G x y < t⁻¹} := by
        intro y hy
        have h1 : t < (max (rd G x y) D)⁻¹ := hy
        have h2 : max (rd G x y) D < t⁻¹ := by
          simpa only [inv_inv] using inv_strictAnti₀ ht' h1
        exact lt_of_le_of_lt (le_max_left _ _) h2
      have hms : MeasurableSet {y : Pos | rd G x y < t⁻¹} :=
        measurableSet_lt (((VPFPChaos.Hierarchy.rd_continuous G).comp
          (continuous_const.prodMk continuous_id)).measurable) measurable_const
      have hvol : volume ({y : Pos | rd G x y < t⁻¹} ∩ G.cell) ≤
          ENNReal.ofReal ((t⁻¹)^3) * volume (Metric.ball (0 : Pos) 1) := by
        cases G
        · exact VPFPChaos.Hierarchy.vol_rd_cell_le_whole x _ (inv_nonneg.mpr ht'.le)
        · exact VPFPChaos.Hierarchy.vol_rd_cell_le_torus x _ (inv_nonneg.mpr ht'.le)
      have hb := (measure_mono (μ := μ) hs).trans
        ((Measure.restrict_apply hms).trans_le hvol)
      refine (show μ {y | t < f y} * ENNReal.ofReal (g t) ≤ (ENNReal.ofReal ((t⁻¹)^3) * volume (Metric.ball (0 : Pos) 1)) * ENNReal.ofReal (g t) by gcongr).trans_eq ?_
      unfold g c
      rw [mul_comm (ENNReal.ofReal ((t⁻¹)^3)) _, mul_assoc, ← ENNReal.ofReal_mul
        (pow_nonneg (inv_nonneg.mpr ht'.le) _)]
      have h4 : t⁻¹ ^ (3 : ℕ) * (4 * t^3) = 4 := by field_simp
      rw [h4]
      norm_num [mul_comm]
    · have hempty : {y | t < f y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun y hy => hcut ((show t < f y from hy).trans_le (hfD y)))
      rw [hempty, measure_empty, zero_mul]
      exact bot_le
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioo 0 D⁻¹).indicator (fun _ : ℝ => c) t :=
      setLIntegral_mono' measurableSet_Ioi hpt
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        show Ioo (0 : ℝ) D⁻¹ ∩ Ioi 0 = Ioo 0 D⁻¹ from inter_eq_left.mpr (fun _ h => h.1), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Ioo, sub_zero]

/-- The square-density bound obtained by splitting at density one. -/
theorem thin_density_square (G : Geometry) (Cρ : ℝ) (ρ : Measure Pos)
    [IsProbabilityMeasure ρ] (hρ : PosLaw G ρ Cρ) :
    ∃ r : Pos → ℝ, Measurable r ∧ (∀ y, 0 ≤ r y) ∧
       ρ = (volume.restrict G.cell).withDensity (fun y => ENNReal.ofReal (r y)) ∧
       (∫⁻ y in G.cell, ENNReal.ofReal (r y)^2) ≤ 1 + (ENNReal.ofReal Cρ)^256 := by
  obtain ⟨r,hr,hr0,hρr,hL⟩ := hρ.dens
  let μ : Measure Pos := volume.restrict G.cell
  let R := fun y : Pos => ENNReal.ofReal (r y)
  have hRM : Measurable R := hr.ennreal_ofReal
  have hrc : ρ = μ.withDensity R := by
    have he : ρ.restrict G.cell = ρ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ.cell)
    conv_lhs => rw [← he, hρr, restrict_withDensity (measurableSet_cell G)]
  have hrone : ∫⁻ y, R y ∂μ = 1 := by
    have hmass := withDensity_apply (μ := μ) R MeasurableSet.univ
    rw [← hrc, measure_univ, setLIntegral_univ] at hmass
    exact hmass.symm
  have hrnorm (y : Pos) : R y = ‖r y‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hr0 y)]
  have hroot : (∫⁻ y, (R y) ^ (256 : ℝ) ∂μ)^((1 : ℝ)/256) ≤ ENNReal.ofReal Cρ := by
    simp_rw [hrnorm]
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ)
      (by norm_num : (256 : ℝ≥0∞) ≠ 0) (by norm_num : (256 : ℝ≥0∞) ≠ ⊤)
      hr.aestronglyMeasurable
    norm_num at he ⊢
    exact he.symm.trans_le hL
  have h256 : (∫⁻ y, (R y)^256 ∂μ) ≤ (ENNReal.ofReal Cρ)^256 := by
    have hh := ENNReal.rpow_le_rpow hroot (by norm_num : 0 ≤ (256 : ℝ))
    rw [← ENNReal.rpow_mul, show (1 : ℝ)/256*256 = 1 by norm_num, ENNReal.rpow_one] at hh
    simpa only [show (256 : ℝ) = ↑(256 : ℕ) by norm_num, ENNReal.rpow_natCast] using hh
  refine ⟨r,hr,hr0,hrc,?_⟩
  change (∫⁻ y, (R y)^2 ∂μ) ≤ _
  have hp (y : Pos) : (R y)^2 ≤ R y + (R y)^256 := by
    by_cases h : R y ≤ 1
    · calc
        (R y)^2 = R y * R y := pow_two _
        _ ≤ R y * 1 := by gcongr
        _ ≤ _ := by simp
    · have hle : (R y)^2 ≤ (R y)^256 :=
        pow_le_pow_right₀ (le_of_not_ge h) (by norm_num)
      exact hle.trans (le_add_of_nonneg_left bot_le)
  calc
    _ ≤ ∫⁻ y, R y + (R y)^256 ∂μ := lintegral_mono hp
    _ = (∫⁻ y, R y ∂μ) + (∫⁻ y, (R y)^256 ∂μ) := lintegral_add_left hRM _
    _ ≤ _ := by rw [hrone]; gcongr


/-- A symmetric nonnegative row weight transfers to a density with square
integral by the pointwise bound `uv ≤ u² + v²`. -/
private theorem thin_weight_density {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (R : α → ℝ≥0∞) (hRm : Measurable R) (k : α → α → ℝ≥0∞)
    (hKm : Measurable (Function.uncurry k)) (hKs : ∀ x y, k x y = k y x)
    (B L : ℝ≥0∞) (hK : ∀ x, (∫⁻ y, k x y ∂μ) ≤ B)
    (hR : (∫⁻ x, R x ^ 2 ∂μ) ≤ L) :
    (∫⁻ x, ∫⁻ y, k x y ∂(μ.withDensity R) ∂(μ.withDensity R)) ≤ 2*L*B := by
  have hKx (x : α) : Measurable (k x) :=
    hKm.comp (measurable_const.prodMk measurable_id)
  have hrs (x y : α) : R x * R y ≤ R x ^ 2 + R y ^ 2 := by
    by_cases h : R x ≤ R y
    · exact ((mul_le_mul_left h (R y)).trans_eq (pow_two _).symm).trans
        (le_add_of_nonneg_left bot_le)
    · exact ((mul_le_mul_right (le_of_not_ge h) (R x)).trans_eq (pow_two _).symm).trans
        (le_add_of_nonneg_right bot_le)
  have hrowM : Measurable (fun x => ∫⁻ y, R y * k x y ∂μ) :=
    ((hRm.comp measurable_snd).mul hKm).lintegral_prod_right'
  have e₁ (x : α) : (∫⁻ y, k x y ∂(μ.withDensity R)) = ∫⁻ y, R y * k x y ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ hRm (hKx x)
  let u := fun x y : α => k x y * R x ^ 2
  let v := fun x y : α => k x y * R y ^ 2
  have hum : Measurable (Function.uncurry u) :=
    hKm.mul ((hRm.comp measurable_fst).pow_const _)
  have hvm : Measurable (Function.uncurry v) :=
    hKm.mul ((hRm.comp measurable_snd).pow_const _)
  have e₂ (x : α) : R x * (∫⁻ y, R y * k x y ∂μ) =
      ∫⁻ y, k x y * (R x * R y) ∂μ := by
    have hh : Measurable (fun y => R y * k x y) := hRm.mul (hKx x)
    rw [← lintegral_const_mul _ hh]
    apply lintegral_congr
    intro y
    ac_rfl
  have hu : (∫⁻ x, ∫⁻ y, u x y ∂μ ∂μ) ≤ L*B := by
    have hh (x : α) : (∫⁻ y, u x y ∂μ) ≤ R x ^ 2 * B := by
      change (∫⁻ y, k x y * R x ^ 2 ∂μ) ≤ _
      rw [lintegral_mul_const _ (hKx x)]
      exact (mul_le_mul_left (hK x) _).trans_eq (mul_comm _ _)
    refine (lintegral_mono hh).trans ?_
    rw [lintegral_mul_const _ (hRm.pow_const 2)]
    exact mul_le_mul_left hR _
  have hv : (∫⁻ x, ∫⁻ y, v x y ∂μ ∂μ) ≤ L*B := by
    rw [lintegral_lintegral_swap hvm.aemeasurable]
    have e (x y : α) : v y x = u x y := by dsimp [u,v]; rw [hKs y x]
    simp_rw [e]
    exact hu
  simp_rw [e₁]
  rw [lintegral_withDensity_eq_lintegral_mul _ hRm hrowM]
  change (∫⁻ x, R x * (∫⁻ y, R y * k x y ∂μ) ∂μ) ≤ _
  simp_rw [e₂]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, u x y + v x y ∂μ ∂μ :=
      lintegral_mono (fun x => lintegral_mono (fun y => by
        change _ ≤ k x y * R x ^ 2 + k x y * R y ^ 2
        rw [← mul_add]; exact mul_le_mul_right (hrs x y) _))
    _ = (∫⁻ x, ∫⁻ y, u x y ∂μ ∂μ) + (∫⁻ x, ∫⁻ y, v x y ∂μ ∂μ) := by
      have h₁ (x : α) : Measurable (u x) :=
        hum.comp (measurable_const.prodMk measurable_id)
      simp_rw [lintegral_add_left (h₁ _) _]
      exact lintegral_add_left hum.lintegral_prod_right' _
    _ ≤ _ := by rw [mul_assoc, two_mul]; exact add_le_add hu hv

/-- Pair integral from a symmetric capped Coulomb row majorant. -/
theorem thin_capped_pair_lintegral (G : Geometry) {D : ℝ} (hD : 0 < D) (Cρ : ℝ)
    (ρ : Measure Pos) [IsProbabilityMeasure ρ] (hρ : PosLaw G ρ Cρ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((max (rd G x y) D)⁻¹ ^ (4 : ℕ)) ∂ρ ∂ρ) ≤
      2 * (1 + (ENNReal.ofReal Cρ)^256) *
        ((4 * volume (Metric.ball (0 : Pos) 1)) * ENNReal.ofReal D⁻¹) := by
  obtain ⟨r,hr,_,hρr,h2⟩ := thin_density_square G Cρ ρ hρ
  have hk : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal ((max (rd G p.1 p.2) D)⁻¹ ^ (4 : ℕ))) :=
    (((VPFPChaos.Hierarchy.rd_continuous G).max continuous_const).measurable.inv.pow_const
      4).ennreal_ofReal
  rw [hρr]
  exact thin_weight_density (volume.restrict G.cell) _ hr.ennreal_ofReal
    (fun x y => ENNReal.ofReal ((max (rd G x y) D)⁻¹ ^ (4 : ℕ))) hk
    (fun x y => by rw [VPFPChaos.Hierarchy.rd_comm G x y]) _ _
    (thin_capped_row_lintegral G hD) h2

/-- Product marks at distinct labels have the two-fold marginal,
even when different projections of a mark are used at the two labels. -/
theorem thin_distinct_pair {N : ℕ} (ρ : Measure Pos) [IsProbabilityMeasure ρ]
    {i j : Fin N} (hij : i ≠ j) (f g : Pos × Pos → Pos)
    (hf : MeasurePreserving f (ρ.prod ρ) ρ) (hg : MeasurePreserving g (ρ.prod ρ) ρ) :
    MeasurePreserving (fun z : Fin N → Pos × Pos => (f (z i), g (z j)))
      (Measure.pi fun _ : Fin N => ρ.prod ρ) (ρ.prod ρ) := by
  have hfm := hf.comp (measurePreserving_eval (fun _ : Fin N => ρ.prod ρ) i)
  have hgm := hg.comp (measurePreserving_eval (fun _ : Fin N => ρ.prod ρ) j)
  have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => ρ.prod ρ)
     (X := fun k => if k = i then f else g) (fun k => by
       split <;> first | exact hf.measurable.aemeasurable | exact hg.measurable.aemeasurable)
  have hfi : (fun ω : Fin N → Pos × Pos => (if i = i then f else g) (ω i)) =
      f ∘ Function.eval i := by ext ω; simp
  have hgj : (fun ω : Fin N → Pos × Pos => (if j = i then f else g) (ω j)) =
      g ∘ Function.eval j := by ext ω; simp [hij.symm]
  have hInd : ProbabilityTheory.IndepFun (f ∘ Function.eval i) (g ∘ Function.eval j)
      (Measure.pi fun _ : Fin N => ρ.prod ρ) := by
    have hh := hi.indepFun hij
    rw [← hfi, ← hgj]
    exact hh
  have hprod := hInd.map_prod_eq_prod_map_map hfm.measurable.aemeasurable hgm.measurable.aemeasurable
  rw [hfm.map_eq,hgm.map_eq] at hprod
  exact ⟨hfm.measurable.prodMk hgm.measurable,hprod⟩

/-- The expected squared norm of a far force at two independent positions
is of order the reciprocal cutoff. -/
theorem thin_far_pair_second_moment (I : Interaction) (Cρ : ℝ) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ],
      PosLaw I.geom ρ Cρ →
      (∫ p : Pos × Pos, ‖KD I (Dd N) (p.1-p.2)‖^2 ∂(ρ.prod ρ)) ≤ C / Dd N := by
  obtain ⟨K,hK,hKb⟩ := thin_KD_bounds I
  let L : ℝ≥0∞ := 2*(1+(ENNReal.ofReal Cρ)^256)*(4*volume (Metric.ball (0 : Pos) 1))
  have hL : L ≠ ⊤ := by
    dsimp only [L]
    have hvol : volume (Metric.ball (0 : Pos) 1) ≠ ⊤ := measure_ball_lt_top.ne
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩))
      (ENNReal.mul_ne_top (by norm_num) hvol)
  refine ⟨K^2*L.toReal+1, by positivity, ?_⟩
  intro N hN ρ _ hρ
  have hD : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hN) _
  let k := fun p : Pos × Pos => ENNReal.ofReal ((max (rd I.geom p.1 p.2) (Dd N))⁻¹ ^ (4 : ℕ))
  let F := fun p : Pos × Pos => ‖KD I (Dd N) (p.1-p.2)‖^2
  have hk : Measurable k :=
    (((VPFPChaos.Hierarchy.rd_continuous I.geom).max continuous_const).measurable.inv.pow_const
      4).ennreal_ofReal
  have hF : Measurable F := (((measurable_KD I (Dd N)).comp
    (measurable_fst.sub measurable_snd)).norm.pow_const 2)
  have hpt (p : Pos × Pos) : ENNReal.ofReal (F p) ≤ ENNReal.ofReal (K^2) * k p := by
    let r := max (rd I.geom p.1 p.2) (Dd N)
    have hpos : 0 < r := hD.trans_le (le_max_right _ _)
    have hh : ‖KD I (Dd N) (p.1-p.2)‖ ≤ K * (r⁻¹)^2 := by
      have hb := (hKb N hN (p.1-p.2)).1
      change ‖KD I (Dd N) (p.1-p.2)‖ ≤ K * r ^ (-2 : ℝ) at hb
      simpa only [Real.rpow_neg hpos.le, Real.rpow_two, inv_pow] using hb
    change ENNReal.ofReal (F p) ≤ ENNReal.ofReal (K^2) * ENNReal.ofReal ((r⁻¹)^4)
    rw [← ENNReal.ofReal_mul (sq_nonneg K)]
    apply ENNReal.ofReal_le_ofReal
    change ‖KD I (Dd N) (p.1-p.2)‖^2 ≤ K^2 * (r⁻¹)^4
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by ring)
  have hb : (∫⁻ p, k p ∂(ρ.prod ρ)) ≤ L * ENNReal.ofReal ((Dd N)⁻¹) := by
    rw [lintegral_prod k hk.aemeasurable]
    exact (thin_capped_pair_lintegral I.geom hD Cρ ρ hρ).trans_eq (mul_assoc _ _ _).symm
  have hLf : (∫⁻ p, ENNReal.ofReal (F p) ∂(ρ.prod ρ)) ≤
      ENNReal.ofReal (K^2) * (L * ENNReal.ofReal ((Dd N)⁻¹)) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul _ hk]
    exact mul_le_mul_right hb _
  have htop : ENNReal.ofReal (K^2) * (L * ENNReal.ofReal ((Dd N)⁻¹)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top)
  have hFn : 0 ≤ᵐ[ρ.prod ρ] F := Filter.Eventually.of_forall (fun p => sq_nonneg _)
  have hei : (∫ p, F p ∂(ρ.prod ρ)) =
      (∫⁻ p, ENNReal.ofReal (F p) ∂(ρ.prod ρ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hFn hF.aestronglyMeasurable
  have hro := ENNReal.toReal_mono htop hLf
  have hconst : (ENNReal.ofReal (K^2) * (L * ENNReal.ofReal ((Dd N)⁻¹))).toReal =
      (K^2*L.toReal) / Dd N := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg K),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le), div_eq_mul_inv, mul_assoc]
  change (∫ p, F p ∂(ρ.prod ρ)) ≤ _
  exact hei.le.trans (hro.trans (hconst.le.trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD.le)))

/-- On the active labels, the two opposing assignments have probability
one sixteenth when the labels are distinct. -/
theorem thinLawOn_pair_probability {N : ℕ} (J : Finset (Fin N)) {i j : Fin N}
    (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
    thinLawOn J {a | a i = 0 ∧ a j = 1} = (16 : ℝ≥0∞)⁻¹ := by
  have (k : Fin N) : IsProbabilityMeasure (if k ∈ J then assignLaw else Measure.dirac 2) := by
    split <;> infer_instance
  let F := fun k : Fin N => if k = i then ({0} : Set (Fin 3)) else {1}
  have hS : {a : Fin N → Fin 3 | a i = 0 ∧ a j = 1} =
      (({i,j} : Finset (Fin N)) : Set (Fin N)).pi F := by
    ext a
    simp [F,hij.symm]
  rw [hS,thinLawOn,Measure.pi_pi_finset,Finset.prod_insert (by simpa using hij),Finset.prod_singleton]
  simp only [F,ite_eq_left rfl,ite_eq_right hij.symm,ite_eq_left hi,ite_eq_left hj]
  norm_num [assignLaw, add_apply, smul_apply, Measure.dirac_apply]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
  norm_num

/-- Each edge of a fixed bipartition has a cutoff-scale second moment. -/
theorem thin_Dz_second_moment (I : Interaction) (Cρ : ℝ) :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ],
      PosLaw I.geom ρ Cρ → ∀ {i j : Fin N}, i ≠ j →
      (∫ z, ‖Dz (thinDiff I N (Dd N)) i j z‖^2
        ∂(Measure.pi fun _ : Fin N => ρ.prod ρ)) ≤ (N : ℝ)⁻¹ ^ (2 : ℕ) * (C / Dd N) := by
  obtain ⟨C,hC,hF⟩ := thin_far_pair_second_moment I Cρ
  obtain ⟨K,hK,hKb⟩ := thin_KD_bounds I
  refine ⟨4*C,by positivity,?_⟩
  intro N hN ρ _ hρ i j hij
  let μ := Measure.pi fun _ : Fin N => ρ.prod ρ
  let F := fun p : Pos × Pos => ‖KD I (Dd N) (p.1-p.2)‖^2
  let l := fun z : Fin N → Pos × Pos => ((z i).1,(z j).1)
  let r := fun z : Fin N → Pos × Pos => ((z i).1,(z j).2)
  have hFm : Measurable F :=
    (((measurable_KD I _).comp (measurable_fst.sub measurable_snd)).norm.pow_const 2)
  have hl : MeasurePreserving l μ (ρ.prod ρ) :=
    thin_distinct_pair ρ hij _ _ measurePreserving_fst measurePreserving_fst
  have hr : MeasurePreserving r μ (ρ.prod ρ) :=
    thin_distinct_pair ρ hij _ _ measurePreserving_fst measurePreserving_snd
  have hpush (g : (Fin N → Pos × Pos) → Pos × Pos) (hg : MeasurePreserving g μ (ρ.prod ρ)) :
      (∫ z, F (g z) ∂μ) = ∫ p, F p ∂(ρ.prod ρ) := by
    rw [← hg.map_eq]
    exact (integral_map hg.measurable.aemeasurable hFm.aestronglyMeasurable).symm
  have hD : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hN) _
  let b := (N : ℝ)⁻¹ ^ (2 : ℕ)
  have hb : 0 ≤ b := sq_nonneg _
  have hFi (g : (Fin N → Pos × Pos) → Pos × Pos) (hg : Measurable g) :
      Integrable (fun z => F (g z)) μ := by
    refine (integrable_const ((K * (Dd N)^(-2 : ℝ))^2)).mono' ?_ ?_
    · exact (hFm.comp hg).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKb N hN _).2 2
  have hpt (z : Fin N → Pos × Pos) : ‖Dz (thinDiff I N (Dd N)) i j z‖^2 ≤
      b * (2 * F (l z) + 2 * F (r z)) := by
    let a := KD I (Dd N) ((z i).1-(z j).1)
    let d := KD I (Dd N) ((z i).1-(z j).2)
    change ‖(N : ℝ)⁻¹ • (a-d)‖^2 ≤ b * (2*‖a‖^2+2*‖d‖^2)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    apply mul_le_mul_of_nonneg_left _ hb
    have hnd := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a d) 2
    nlinarith [sq_nonneg (‖a‖-‖d‖)]
  have hDz (z : Fin N → Pos × Pos) : ‖Dz (thinDiff I N (Dd N)) i j z‖^2 =
      ‖thinDiff I N (Dd N) (z i).1 (z j).1 (z j).2‖^2 := rfl
  have hZ : Measurable (fun z : Fin N → Pos × Pos =>
      ‖Dz (thinDiff I N (Dd N)) i j z‖^2) := by
    simp_rw [hDz]
    exact ((thinDiff_measurable I N _).comp
      ((measurable_fst.comp (measurable_pi_apply i)).prodMk
        ((measurable_fst.comp (measurable_pi_apply j)).prodMk
          (measurable_snd.comp (measurable_pi_apply j))))).norm.pow_const 2
  let U := fun z : Fin N → Pos × Pos => 2 * F (l z)
  let V := fun z : Fin N → Pos × Pos => 2 * F (r z)
  have hU : Integrable U μ := (hFi l hl.measurable).const_mul 2
  have hV : Integrable V μ := (hFi r hr.measurable).const_mul 2
  have hdom : Integrable (fun z => b * (U z + V z)) μ := (hU.add hV).const_mul b
  have hzi : Integrable (fun z => ‖Dz (thinDiff I N (Dd N)) i j z‖^2) μ := by
    refine hdom.mono' hZ.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt z
  refine (integral_mono hzi hdom hpt).trans ?_
  rw [integral_const_mul, integral_add hU hV]
  rw [show (∫ z, U z ∂μ) = 2 * ∫ p, F p ∂(ρ.prod ρ) by
    unfold U; rw [integral_const_mul, hpush l hl]]
  rw [show (∫ z, V z ∂μ) = 2 * ∫ p, F p ∂(ρ.prod ρ) by
    unfold V; rw [integral_const_mul, hpush r hr]]
  apply mul_le_mul_of_nonneg_left _ hb
  have hn := hF N hN ρ hρ
  change (∫ p, F p ∂(ρ.prod ρ)) ≤ C / Dd N at hn
  rw [mul_div_assoc]
  linarith

open Classical in
/-- Bounded exponential integrand of the thinning statistic, with all
three variables explicit. -/
noncomputable def thinExpIntegrand (I : Interaction) (N : ℕ) (D q A : ℝ)
    (p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3))) : ℝ :=
  Real.exp (q * (if GoodM I N D A p.1 p.2.1 p.2.2 then 1 else 0) *
    ∑ i, ‖Mone I N D p.1 p.2.1 p.2.2 i‖^2)

/-- Joint measurability and uniform pointwise bounds for the thinned
exponential integrand. -/
theorem thinExpIntegrand_control (I : Interaction) (N : ℕ) (D q A : ℝ) (hq : 0 ≤ q) :
    Measurable (thinExpIntegrand I N D q A) ∧
      ∀ p, 1 ≤ thinExpIntegrand I N D q A p ∧
        thinExpIntegrand I N D q A p ≤ Real.exp (q * N * A^2) := by
  classical
  refine ⟨?_,?_⟩
  · apply Real.measurable_exp.comp
    apply Measurable.mul
    · exact measurable_const.mul (Measurable.ite (measurableSet_GoodM I N D A)
        measurable_const measurable_const)
    · exact Finset.measurable_sum _ (fun i _ =>
        ((Finset.measurable_sum _ (fun j _ => measurable_Mmat I N D i j)).norm.pow_const 2))
  intro p
  unfold thinExpIntegrand
  constructor
  · apply Real.one_le_exp
    split <;> positivity
  · apply Real.exp_le_exp.mpr
    by_cases hg : GoodM I N D A p.1 p.2.1 p.2.2
    · rw [ite_eq_left hg,mul_one,mul_assoc]
      have hi (i : Fin N) : ‖Mone I N D p.1 p.2.1 p.2.2 i‖ ≤ A :=
        (norm_sum_le _ _).trans (hg.1 i)
      have hh : ∑ i, ‖Mone I N D p.1 p.2.1 p.2.2 i‖^2 ≤ (N : ℝ) * A^2 :=
        (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2).trans_eq (by simp)
      exact mul_le_mul_of_nonneg_left hh hq
    · rw [ite_eq_right hg,mul_zero,zero_mul]
      positivity

/-- The exponential integrand is integrable under any finite measure
after measurable substitution of its three arguments. -/
theorem thinExpIntegrand_integrable (I : Interaction) (N : ℕ) (D q A : ℝ) (hq : 0 ≤ q)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3))) (hf : Measurable f) :
    Integrable (fun x => thinExpIntegrand I N D q A (f x)) μ := by
  obtain ⟨hF,hb⟩ := thinExpIntegrand_control I N D q A hq
  refine integrable_of_measurable_bound (C := Real.exp (q * N * A^2)) (hF.comp hf) (fun x => ?_)
  rw [abs_of_nonneg ((show 0 ≤ (1 : ℝ) by norm_num).trans (hb (f x)).1)]
  exact (hb (f x)).2

/-- Exponentiating the log functional recovers exactly the original
thinning average, which is at least one. -/
theorem thin_exp_Vfun (I : Interaction) (N : ℕ) (D q A : ℝ) (hq : 0 ≤ q)
    (ρ : Measure Pos) [IsProbabilityMeasure ρ] (x : Fin N → Pos) :
    Real.exp (Vfun I N D q A ρ x) =
      ∫ y, thinExpIntegrand I N D q A (x,y) ∂((Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)) := by
  let μ := (Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)
  change Real.exp (Real.log (∫ y, thinExpIntegrand I N D q A (x,y) ∂μ)) = _
  have hi := thinExpIntegrand_integrable I N D q A hq μ
    (fun y => (x,y)) (measurable_const.prodMk measurable_id)
  have hlo : (1 : ℝ) ≤ ∫ y, thinExpIntegrand I N D q A (x,y) ∂μ := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hi (fun y =>
      ((thinExpIntegrand_control I N D q A hq).2 (x,y)).1)
  exact Real.exp_log (zero_lt_one.trans_le hlo)

/-- The normalized kernel bound is eventually small compared with any
fixed row and column threshold. -/
theorem thin_entry_eventually (K A : ℝ) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ((N : ℝ)⁻¹ * (2*K*(Dd N)^(-2 : ℝ))) * A ≤ 1/2 := by
  have ht := (tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht' : Filter.Tendsto (fun N : ℕ => 2*K*A*(N : ℝ)^(-(1/4 : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa using ht.const_mul (2*K*A)
  have hev := ht'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N0 1,le_max_right _ _,fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN1
  have he := hN0 N ((le_max_left _ _).trans hN)
  change 2*K*A*(N : ℝ)^(-(1/4 : ℝ)) < 1/2 at he
  rw [Dd, ← Real.rpow_mul hNr.le, ← Real.rpow_neg_one (N : ℝ)]
  calc
    _ = 2*K*A*((N : ℝ)^(-1 : ℝ)*(N : ℝ)^((-(3/8 : ℝ))*(-2))) := by ring
    _ = _ := by rw [← Real.rpow_add hNr]; norm_num
    _ ≤ _ := he.le

/-- The thinned logarithmic exponential moment is bounded by the
reciprocal cutoff. The estimate is uniform across the random assignment. -/
theorem thin_exp_bound (I : Interaction) (Cρ : ℝ) (CA : ℝ) (hCA : 0 < CA) (q : ℝ)
    (hq : 0 < q) (hq4 : q ≤ min (1 / 4) (1 / (4 * CA ^ 2))) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ],
      PosLaw I.geom ρ Cρ →
      Real.log (∫ x, Real.exp (Vfun I N (Dd N) q CA ρ x) ∂(Measure.pi fun _ : Fin N => ρ)) ≤ C / Dd N := by
  classical
  obtain ⟨K,hK,hKb⟩ := thin_KD_bounds I
  obtain ⟨C,hC,hDz⟩ := thin_Dz_second_moment I Cρ
  obtain ⟨N0,hN0,hsmall⟩ := thin_entry_eventually K CA
  refine ⟨C,N0,?_⟩
  intro N hN ρ _ hρ
  have hN1 : 1 ≤ N := hN0.trans hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN1
  let D := Dd N
  let B := (N : ℝ)⁻¹ * (2*K*D^(-2 : ℝ))
  let μ := Measure.pi fun _ : Fin N => ρ
  let ν := thinLaw N
  let F := thinExpIntegrand I N D q CA
  have hD : 0 < D := Real.rpow_pos_of_pos hNr _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB' (x y y' : Pos) : ‖thinDiff I N D x y y'‖ ≤ B := by
    rw [thinDiff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [(hKb N hN1 (x-y)).2,(hKb N hN1 (x-y')).2])
  have hcoeff : 0 ≤ (N : ℝ)⁻¹ ^ (2 : ℕ) * (C / D) := by positivity
  have hfix (a : Fin N → Fin 3) : (∫ p : (Fin N → Pos) × (Fin N → Pos),
      F (p.1,p.2,a) ∂(μ.prod μ)) ≤ Real.exp (C/D) := by
    apply thin_fixed_assignment I ρ a hB hB' hCA (hsmall N hN) hq.le
      (hq4.trans (min_le_left _ _)) (hq4.trans (min_le_right _ _))
    let S₁ := Finset.univ.filter (fun i : Fin N => a i = 0)
    let S₂ := Finset.univ.filter (fun i : Fin N => a i = 1)
    change (∑ i ∈ S₁, ∑ j ∈ S₂, ∫ z, ‖Dz (thinDiff I N D) i j z‖^2
      ∂(Measure.pi fun _ : Fin N => ρ.prod ρ)) ≤ _
    calc
      _ ≤ ∑ i ∈ S₁, ∑ j ∈ S₂, (N : ℝ)⁻¹ ^ (2 : ℕ) * (C / D) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        refine hDz hN1 ρ hρ (fun hij => ?_)
        have h0 : a i = 0 := (Finset.mem_filter.mp hi).2
        have h1 : a j = 1 := (Finset.mem_filter.mp hj).2
        exact (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans (hij ▸ h1))
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (N : ℝ)⁻¹ ^ (2 : ℕ) * (C / D) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => hcoeff) |>.trans
        exact Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hcoeff
      _ = C / D := by simp [nsmul_eq_mul]; field_simp
  have hFa : Integrable F (μ.prod (μ.prod ν)) :=
    thinExpIntegrand_integrable I N D q CA hq.le _ id measurable_id
  have hFb : Integrable (fun p : ((Fin N → Pos) × (Fin N → Pos)) × (Fin N → Fin 3) =>
      F (p.1.1,p.1.2,p.2)) ((μ.prod μ).prod ν) :=
    thinExpIntegrand_integrable I N D q CA hq.le ((μ.prod μ).prod ν) (MeasurableEquiv.prodAssoc : ((Fin N → Pos) × (Fin N → Pos)) × (Fin N → Fin 3) ≃ᵐ (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3))) MeasurableEquiv.prodAssoc.measurable
  have hmain : (∫ x, Real.exp (Vfun I N D q CA ρ x) ∂μ) ≤ Real.exp (C/D) := by
    simp_rw [thin_exp_Vfun I N D q CA hq.le ρ]
    rw [← integral_prod F hFa]
    rw [← (measurePreserving_prodAssoc μ μ ν).integral_comp' F]
    change (∫ p, F (p.1.1,p.1.2,p.2) ∂((μ.prod μ).prod ν)) ≤ _
    rw [integral_prod_symm _ hFb]
    refine (integral_mono hFb.integral_prod_right (integrable_const (Real.exp (C/D))) hfix).trans_eq ?_
    simp
  have hpos : (0 : ℝ) < ∫ x, Real.exp (Vfun I N D q CA ρ x) ∂μ := by
    obtain ⟨hm,hbounds⟩ := Vfun_bounded I N D q CA hq.le ρ
    have hi : Integrable (fun x => Real.exp (Vfun I N D q CA ρ x)) μ :=
      integrable_of_measurable_bound (Real.measurable_exp.comp hm) (fun x => by
        rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (hbounds x).2)
    have h1 : (1 : ℝ) ≤ ∫ x, Real.exp (Vfun I N D q CA ρ x) ∂μ := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hi (fun x =>
        Real.one_le_exp (hbounds x).1)
    exact zero_lt_one.trans_le h1
  exact (Real.log_le_log hpos hmain).trans_eq (Real.log_exp _)

/-- Deleted labels are almost surely assigned to neither class. -/
theorem thinLawOn_ae_support {N : ℕ} (J : Finset (Fin N)) :
    ∀ᵐ a ∂thinLawOn J, ∀ i ∉ J, a i = 2 := by
  classical
  rw [ae_iff]
  let S := {a : Fin N → Fin 3 | ¬ ∀ i ∉ J, a i = 2}
  let F := S.toFinite.toFinset
  have hF : (F : Set (Fin N → Fin 3)) = S := S.toFinite.coe_toFinset
  change thinLawOn J S = 0
  rw [← hF, ← sum_measure_singleton]
  apply Finset.sum_eq_zero
  intro a ha
  have hn : ¬ ∀ i ∉ J, a i = 2 := (show a ∈ S by rw [← hF]; exact ha)
  rw [thinLawOn_singleton, ite_eq_right hn]

/-- Integrating a normalized matrix entry over the active labels
produces its deterministic one-sixteenth weight. -/
theorem thinLawOn_entry_mean (I : Interaction) {N : ℕ} (D : ℝ) (J : Finset (Fin N))
    (x x' : Fin N → Pos) (i j : Fin N) :
    (∫ a, Mmat I N D x x' a i j ∂thinLawOn J) =
      if i ∈ J ∧ j ∈ J ∧ i ≠ j then
        (1 / 16 : ℝ) • thinDiff I N D (x i) (x j) (x' j) else 0 := by
  classical
  by_cases h : i ∈ J ∧ j ∈ J ∧ i ≠ j
  · rw [ite_eq_left h]
    let S := {a : Fin N → Fin 3 | a i = 0 ∧ a j = 1}
    have hs : MeasurableSet S :=
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    let d := thinDiff I N D (x i) (x j) (x' j)
    have he : (fun a => Mmat I N D x x' a i j) = S.indicator (fun _ => d) := by
      funext a
      by_cases ha : a ∈ S
      · rw [indicator_of_mem ha]
        exact ite_eq_left ha
      · rw [indicator_of_notMem ha]
        exact ite_eq_right ha
    rw [he,integral_indicator_const d hs,measureReal_def,
      thinLawOn_pair_probability J h.1 h.2.1 h.2.2]
    norm_num [d]
  · rw [ite_eq_right h]
    have he : (fun a => Mmat I N D x x' a i j) =ᵐ[thinLawOn J] fun _ => 0 := by
      filter_upwards [thinLawOn_ae_support J] with a ha
      unfold Mmat
      refine ite_eq_right (fun hab => h ⟨?_,?_,?_⟩)
      · by_contra hi
        exact (by decide : (0 : Fin 3) ≠ 2) (hab.1.symm.trans (ha i hi))
      · by_contra hj
        exact (by decide : (1 : Fin 3) ≠ 2) (hab.2.symm.trans (ha j hj))
      · intro heq
        exact (by decide : (0 : Fin 3) ≠ 1) (hab.1.symm.trans (heq ▸ hab.2))
    rw [integral_congr_ae he,integral_zero]


/-- Norm-bounded measurable vectors are integrable under finite measures. -/
private theorem thin_integrable_norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → Pos) (hf : Measurable f)
    (B : ℝ) (hb : ∀ a, ‖f a‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The conditional thinning row has mean `1/16` times the centered force. -/
theorem thin_mean_row (I : Interaction) {N : ℕ} (hN : 1 ≤ N)
    (ρ : Measure Pos) [IsProbabilityMeasure ρ] (J : Finset (Fin N)) (x : Fin N → Pos) (i : Fin N) :
    (∫ p, Mone I N (Dd N) x p.1 p.2 i
      ∂((Measure.pi fun _ : Fin N => ρ).prod (thinLawOn J))) =
      (1 / 16 : ℝ) • Yvec I N (Dd N) (hD I (Dd N) ρ) x J i := by
  classical
  obtain ⟨K,hK,hKb⟩ := thin_KD_bounds I
  obtain ⟨C,hC,hCm⟩ := thin_Mmat_bound I
  let D := Dd N
  let μ := Measure.pi fun _ : Fin N => ρ
  let ν := thinLawOn J
  let b := (N : ℝ)⁻¹ * (2*C*D^(-2 : ℝ))
  let M := fun (j : Fin N) (p : (Fin N → Pos) × (Fin N → Fin 3)) =>
    Mmat I N D x p.1 p.2 i j
  have hMm (j : Fin N) : Measurable (M j) :=
    (measurable_Mmat I N D i j).comp (measurable_const.prodMk measurable_id)
  have hMi (j : Fin N) : Integrable (M j) (μ.prod ν) :=
    thin_integrable_norm _ _ (hMm j) b (fun p => hCm N hN x p.1 p.2 i j)
  have hentry (j : Fin N) : (∫ p, M j p ∂(μ.prod ν)) =
      if i ∈ J ∧ j ∈ J ∧ i ≠ j then
        (1/16 : ℝ) • ((N : ℝ)⁻¹ • (KD I D (x i-x j) - hD I D ρ (x i))) else 0 := by
    rw [integral_prod _ (hMi j)]
    simp_rw [show ∀ u : Fin N → Pos, (∫ a, M j (u,a) ∂ν) =
      if i ∈ J ∧ j ∈ J ∧ i ≠ j then
        (1/16 : ℝ) • thinDiff I N D (x i) (x j) (u j) else 0 from
      fun u => thinLawOn_entry_mean I D J x u i j]
    by_cases hij : i ∈ J ∧ j ∈ J ∧ i ≠ j
    · simp only [ite_eq_left hij, thinDiff, integral_smul]
      let H : Pos → Pos := fun y => KD I D (x i - y)
      have hHm : Measurable H :=
        (measurable_KD I D).comp (measurable_const.sub measurable_id)
      have hHi : Integrable (fun u : Fin N → Pos => H (u j)) μ :=
        thin_integrable_norm _ _ (hHm.comp (measurable_pi_apply j)) _
          (fun u => (hKb N hN (x i-u j)).2)
      have hmp := measurePreserving_eval (fun _ : Fin N => ρ) j
      have he : (∫ u : Fin N → Pos, H (u j) ∂μ) = hD I D ρ (x i) := by
        change (∫ u, H (Function.eval j u) ∂μ) = ∫ y, H y ∂ρ
        rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable hHm.aestronglyMeasurable).symm
      rw [integral_sub (integrable_const _) hHi,integral_const,he]
      simp
    · simp [hij]
  change (∫ p, ∑ j, M j p ∂(μ.prod ν)) = _
  rw [integral_finsetSum _ (fun j _ => hMi j)]
  simp_rw [hentry]
  by_cases hi : i ∈ J
  · rw [Yvec, ite_eq_left hi]
    let v := fun j => (1/16 : ℝ) • ((N : ℝ)⁻¹ • (KD I D (x i-x j) - hD I D ρ (x i)))
    have hv (j : Fin N) : (if i ∈ J ∧ j ∈ J ∧ i ≠ j then v j else 0) =
        if j ∈ J.erase i then v j else 0 := by
      simp only [Finset.mem_erase,hi,true_and]
      by_cases hj : j ∈ J
      · by_cases hji : j = i
        · subst j; simp
        · simp [hj,hji,Ne.symm hji]
      · simp [hj]
    change (∑ j, if i ∈ J ∧ j ∈ J ∧ i ≠ j then v j else 0) = _
    simp_rw [hv]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j => j ∈ J.erase i) = J.erase i from
      by ext j; simp, Finset.smul_sum, Finset.smul_sum]
  · simp [hi,Yvec]

/-- Jensen's inequality for the squared norm of a bounded integrable row. -/
private theorem thin_norm_mean_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → Pos) (hf : Integrable f μ)
    (h₂ : Integrable (fun p => ‖f p‖^2) μ) :
    ‖∫ p, f p ∂μ‖^2 ≤ ∫ p, ‖f p‖^2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun p => norm_nonneg (f p))) hf.norm h₂


/-- Exponential Jensen, expressed as an upper bound by a log moment. -/
private theorem thin_integral_le_log_exp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (hf : Integrable f μ)
    (he : Integrable (fun p => Real.exp (f p)) μ) :
    (∫ p, f p ∂μ) ≤ Real.log (∫ p, Real.exp (f p) ∂μ) := by
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun p => Set.mem_univ (f p))) hf he
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hJ)).mpr hJ

/-- A positive measurable function's integral under the active-label
law costs at most `2^|Jᶜ|` times its unconditioned integral. -/
private theorem thin_integral_dom {N : ℕ} (J : Finset (Fin N))
    (ρ : Measure Pos) [IsProbabilityMeasure ρ] (f : ((Fin N → Pos) × (Fin N → Fin 3)) → ℝ)
    (hf : Integrable f ((Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)))
    (hf0 : ∀ p, 0 ≤ f p) :
    (∫ p, f p ∂((Measure.pi fun _ : Fin N => ρ).prod (thinLawOn J))) ≤
      (2 : ℝ)^Jᶜ.card * (∫ p, f p ∂((Measure.pi fun _ : Fin N => ρ).prod (thinLaw N))) := by
  let ν := (Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)
  let c : ℝ≥0∞ := 2^Jᶜ.card
  have hc : c ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hprod : (Measure.pi fun _ : Fin N => ρ).prod (thinLawOn J) ≤ c • ν := by
    have hp := Measure.prod_mono
      (le_rfl : (Measure.pi fun _ : Fin N => ρ) ≤ Measure.pi fun _ : Fin N => ρ) (thinLawOn_le J)
    simpa only [Measure.prod_smul_right,ν,c] using hp
  have hb := integral_mono_measure hprod (Filter.Eventually.of_forall hf0) (hf.smul_measure hc)
  simpa [integral_smul_measure,c,ν,ENNReal.toReal_pow] using hb

/-- The deterministic entry bound times the bad-cloud probability is
bounded uniformly in sample size. -/
private theorem thin_bad_scale (C : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) * (2*C*(Dd N)^(-2 : ℝ))^2) * (N : ℝ)^(-(9 : ℝ)) ≤ (2*C)^2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have he : ((N : ℝ) * (2*C*(Dd N)^(-2 : ℝ))^2) * (N : ℝ)^(-(9 : ℝ)) =
      (2*C)^2 * (N : ℝ)^(-(13/2 : ℝ)) := by
    rw [Dd, ← Real.rpow_mul hNr.le]
    rw [mul_pow,← Real.rpow_mul_natCast hNr.le]
    calc
      _ = (2*C)^2 * (((N : ℝ) * (N : ℝ)^((-(3/8 : ℝ) * (-2)) * (2 : ℕ))) *
          (N : ℝ)^(-(9 : ℝ))) := by ring
      _ = _ := by
        congr 1
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNr, ← Real.rpow_add hNr]
        norm_num
  rw [he]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : -(13/2 : ℝ) ≤ 0))
    (sq_nonneg _)).trans_eq (mul_one _)


/-- The cloud row sums are Borel functions of the positions. -/
private theorem thin_measurable_QiP (G : Geometry) (N : ℕ) [NeZero N] (i : Fin N) :
    Measurable (fun y : Fin N → Pos => QiP G N y i) := by
  let f := fun (j : Fin N) (y : Fin N → Pos) => Qf N (rd G (y i) (y j))
  have hm (j : Fin N) : Measurable (f j) := by
    have hi : Measurable (fun y : Fin N → Pos => y i) := measurable_pi_apply i
    have hj : Measurable (fun y : Fin N → Pos => y j) := measurable_pi_apply j
    have hd : Measurable (dper G) := (Metric.continuous_infDist_pt (s := G.periods)).measurable
    have hr : Measurable (fun y : Fin N → Pos => rd G (y i) (y j)) := hd.comp (hi.sub hj)
    exact ((VPFPChaos.Hierarchy.Qf_continuous N).measurable : Measurable (Qf N)).comp hr
  have hs : Measurable (fun y : Fin N → Pos => ∑ j, f j y) :=
    Finset.measurable_sum _ fun j _ => hm j
  change Measurable (fun y : Fin N → Pos => (N : ℝ)⁻¹ * ∑ j, f j y)
  exact measurable_const.mul hs

/-- Conditional thinning inequality. The exceptional cloud contributes
a bounded additive cost; conditioning costs `m * log 2`. -/
theorem thin_inequality (I : Interaction) (A1 A0 Cρ Bh : ℝ) :
    ∃ CA : ℝ, 0 < CA ∧ ∀ q : ℝ, 0 < q → q ≤ min (1 / 4) (1 / (4 * CA ^ 2)) →
      ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N →
      ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ], PosLaw I.geom ρ Cρ →
      ∀ (x : Fin N → Pos) (J : Finset (Fin N)) (h : Pos → Pos) (m : ℕ), J.card + m = N →
        (∀ y, ‖h y‖ ≤ Bh) →
        (∀ i ∈ J, (N : ℝ)⁻¹ * ∑ j ∈ J, Qf N (rd I.geom (x i) (x j)) ≤ A1) →
        (Measure.pi fun _ : Fin N => ρ) {x' | ∃ i, A0 ≤ QiP I.geom N x' i} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(9 : ℝ))) →
        (∀ y, h y = hD I (Dd N) ρ y) →
        (q / 256) * ∑ i, ‖Yvec I N (Dd N) h x J i‖ ^ 2 ≤
          C + m * Real.log 2 + Vfun I N (Dd N) q CA ρ x := by
  classical
  obtain ⟨K,hK,hGood⟩ := thin_GoodM_of_Q I
  obtain ⟨C,hC,hCm⟩ := thin_Mmat_bound I
  let CA := 5*K*(max A1 0 + max A0 0) + 1
  have hCA : 0 < CA := by dsimp [CA]; positivity
  refine ⟨CA,hCA,fun q hq hqCA => ⟨(2*C)^2,1,?_⟩⟩
  intro N hN ρ _ _ x J h m hcard _ hrow hbad hh
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have : NeZero N := ⟨hN0.ne'⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hq1 : q ≤ 1 := (hqCA.trans (min_le_left _ _)).trans (by norm_num)
  have hh' : h = hD I (Dd N) ρ := funext hh
  subst h
  let D := Dd N
  let B := 2*C*D^(-2 : ℝ)
  let R : ℝ := (N : ℝ)*B^2
  let μ := Measure.pi fun _ : Fin N => ρ
  let ν := thinLawOn J
  let η := μ.prod ν
  let P := (Fin N → Pos) × (Fin N → Fin 3)
  let M := fun (i : Fin N) (p : P) => Mone I N D x p.1 p.2 i
  let U := fun p : P => ∑ i, ‖M i p‖^2
  let E : Set P := {p | GoodM I N D CA x p.1 p.2}
  let W := E.indicator U
  let F := fun p : P => thinExpIntegrand I N D q CA (x,p)
  let bad : Set (Fin N → Pos) := {y | ∃ i, A0 ≤ QiP I.geom N y i}
  let S : Set P := Prod.fst ⁻¹' bad
  have hDpos : 0 < D := Real.rpow_pos_of_pos hNr _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let emb : P → (Fin N → Pos) × P := fun p => (x,p)
  have hemb : Measurable emb := measurable_const.prodMk measurable_id
  have hEm : MeasurableSet E := by
    show MeasurableSet (emb ⁻¹' {p : (Fin N → Pos) × P |
      GoodM I N D CA p.1 p.2.1 p.2.2})
    exact (measurableSet_GoodM I N D CA).preimage hemb
  have hbadm : MeasurableSet bad := by
    have he : bad = ⋃ i : Fin N, {y | A0 ≤ QiP I.geom N y i} := by ext y; simp [bad]
    rw [he]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (thin_measurable_QiP I.geom N i)
  have hSm : MeasurableSet S := hbadm.preimage measurable_fst
  have hS : η S = μ bad := by
    have hp : MeasurePreserving Prod.fst η μ := measurePreserving_fst
    rw [← hp.map_eq]
    exact (Measure.map_apply measurable_fst hbadm).symm
  have hSreal : η.real S ≤ (N : ℝ)^(-(9 : ℝ)) := by
    rw [measureReal_def,hS]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg hNr.le _))
  have hMm (i : Fin N) : Measurable (M i) :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_Mmat I N D i j).comp hemb
  have hMb (i : Fin N) (p : P) : ‖M i p‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin N, (N : ℝ)⁻¹ * B := Finset.sum_le_sum fun j _ =>
        hCm N hN x p.1 p.2 i j
      _ = _ := by simp [nsmul_eq_mul, hNr.ne']
  have hUm : Measurable U :=
    Finset.measurable_sum _ fun i _ => (hMm i).norm.pow_const 2
  have hU0 (p : P) : 0 ≤ U p := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hUb (p : P) : U p ≤ R :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hMb i p) 2).trans_eq (by
      simp [R,nsmul_eq_mul])
  have hWm : Measurable W := hUm.indicator hEm
  have hW0 (p : P) : 0 ≤ W p := by by_cases hp : p ∈ E <;> simp [W,hp,hU0]
  have hWb (p : P) : W p ≤ R := by by_cases hp : p ∈ E <;> simp [W,hp,hUb,hR]
  have hUi : Integrable U η := integrable_of_measurable_bound (C := R) hUm (fun p => by
    rw [abs_of_nonneg (hU0 p)]; exact hUb p)
  have hWi : Integrable W η := integrable_of_measurable_bound (C := R) hWm (fun p => by
    rw [abs_of_nonneg (hW0 p)]; exact hWb p)
  have hmean (i : Fin N) : (∫ p, M i p ∂η) =
      (1/16 : ℝ) • Yvec I N D (hD I D ρ) x J i := thin_mean_row I hN ρ J x i
  have hJensen : (1/256 : ℝ) * ∑ i, ‖Yvec I N D (hD I D ρ) x J i‖^2 ≤ ∫ p, U p ∂η := by
    have hsq (i : Fin N) : Integrable (fun p => ‖M i p‖^2) η :=
      integrable_of_measurable_bound (C := B^2) ((hMm i).norm.pow_const 2) (fun p => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hMb i p) 2)
    change _ ≤ ∫ p, ∑ i, ‖M i p‖^2 ∂η
    rw [integral_finsetSum _ (fun i _ => hsq i),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := thin_norm_mean_sq η (M i) (thin_integrable_norm η _ (hMm i) B (hMb i)) (hsq i)
    rw [hmean i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16),mul_pow] at hi
    norm_num at hi ⊢
    exact hi
  have hsupport : ∀ᵐ p : P ∂η, ∀ i ∉ J, p.2 i = 2 :=
    (show MeasurePreserving Prod.snd η ν from measurePreserving_snd).quasiMeasurePreserving.tendsto_ae.eventually
      (thinLawOn_ae_support J)
  have hcomparison : U ≤ᵐ[η] fun p => W p + S.indicator (fun _ => R) p := by
    filter_upwards [hsupport] with p hp
    change U p ≤ W p + S.indicator (fun _ => R) p
    by_cases hs : p ∈ S
    · rw [indicator_of_mem hs]
      exact (hUb p).trans (le_add_of_nonneg_left (hW0 p))
    · have hGa : ∀ i, p.2 i = 0 ∨ p.2 i = 1 → i ∈ J := by
        intro i hi
        by_contra hn
        rcases hi with h0|h1
        · exact (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans (hp i hn))
        · exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans (hp i hn))
      have hGb : ∀ i, QiP I.geom N p.1 i ≤ max A0 0 := by
        intro i
        exact (lt_of_not_ge (fun hi => hs ⟨i,hi⟩)).le.trans (le_max_left _ _)
      have hg := hGood hN x p.1 J p.2 (le_max_right A1 0) (le_max_right A0 0) hGa
        (fun i hi => (hrow i hi).trans (le_max_left _ _)) hGb
      have hg' : p ∈ E := ⟨fun i => (hg.1 i).trans (le_add_of_nonneg_right zero_le_one),
        fun j => (hg.2 j).trans (le_add_of_nonneg_right zero_le_one)⟩
      simp [W, hg', hs]
  have hUW : (∫ p, U p ∂η) ≤ (∫ p, W p ∂η) + (2*C)^2 := by
    have hI : Integrable (S.indicator (fun _ : P => R)) η :=
      (integrable_const R).indicator hSm
    have hv := integral_mono_ae hUi (hWi.add hI) hcomparison
    rw [integral_add' hWi hI,integral_indicator_const R hSm,smul_eq_mul] at hv
    refine hv.trans (add_le_add le_rfl ?_)
    exact ((mul_le_mul_of_nonneg_right hSreal hR).trans_eq (mul_comm _ _)).trans (thin_bad_scale C hN)
  have hFexp (p : P) : F p = Real.exp (q * W p) := by
    by_cases he : p ∈ E
    · have hgood : GoodM I N D CA x p.1 p.2 := he
      simp [F, thinExpIntegrand, hgood, W, he, U, M]
    · have hgood : ¬ GoodM I N D CA x p.1 p.2 := he
      simp [F, thinExpIntegrand, hgood, W, he]
  have hFiOn : Integrable F η := thinExpIntegrand_integrable I N D q CA hq.le η
    (fun p => (x,p)) (measurable_const.prodMk measurable_id)
  have hFi : Integrable F (μ.prod (thinLaw N)) := thinExpIntegrand_integrable I N D q CA hq.le _
    (fun p => (x,p)) (measurable_const.prodMk measurable_id)
  have hFlo (p : P) : 1 ≤ F p := ((thinExpIntegrand_control I N D q CA hq.le).2 (x,p)).1
  have hFpos : (0 : ℝ) < ∫ p, F p ∂η := zero_lt_one.trans_le (by
    simpa using integral_mono (integrable_const (1 : ℝ)) hFiOn hFlo)
  have hFpos' : (0 : ℝ) < ∫ p, F p ∂(μ.prod (thinLaw N)) := zero_lt_one.trans_le (by
    simpa using integral_mono (integrable_const (1 : ℝ)) hFi hFlo)
  have hWlog : q * (∫ p, W p ∂η) ≤ Real.log (∫ p, F p ∂η) := by
    have he : (fun p => Real.exp (q * W p)) = F := funext (fun p => (hFexp p).symm)
    have hj := thin_integral_le_log_exp η (fun p => q * W p) (hWi.const_mul q)
      (he.symm ▸ hFiOn : Integrable (fun p => Real.exp (q * W p)) η)
    rwa [integral_const_mul,he] at hj
  have hLc : Jᶜ.card = m := by have he := Finset.card_compl J; simp at he; omega
  have hdom := thin_integral_dom J ρ F hFi (fun p => zero_le_one.trans (hFlo p))
  change (∫ p, F p ∂η) ≤ _ at hdom
  rw [hLc] at hdom
  have hlog : Real.log (∫ p, F p ∂η) ≤
      m * Real.log 2 + Vfun I N D q CA ρ x := by
    have ht := Real.log_le_log hFpos hdom
    rw [Real.log_mul (by positivity) hFpos'.ne', Real.log_pow] at ht
    exact ht
  change (q/256) * (∑ i, ‖Yvec I N D (hD I D ρ) x J i‖^2) ≤ _
  calc
    _ ≤ q * (∫ p, U p ∂η) := by
      convert mul_le_mul_of_nonneg_left hJensen hq.le using 1
      ring
    _ ≤ q * ((∫ p, W p ∂η) + (2*C)^2) := mul_le_mul_of_nonneg_left hUW hq.le
    _ ≤ _ := by
      have hbq := mul_le_mul_of_nonneg_right hq1 (sq_nonneg (2*C))
      rw [one_mul] at hbq
      rw [mul_add]
      linarith only [hWlog,hlog,hbq]

end VPFPChaos
