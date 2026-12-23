module

public import VPFPChaos.Stops.Defs
public import VPFPChaos.Infra.Wiener.MaxBound
public import VPFPChaos.Limit.Kernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The pathwise and combinatorial mesh estimates (STOPS group M). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace VPFPChaos.Stops

/-- The row weight changes by at most a factor four over a displacement R/5. -/
theorem Qf_move : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ r r' : ℝ,
    0 ≤ r → 0 ≤ r' → |r - r'| ≤ Rr N / 5 → Qf N r ≤ 4 * Qf N r' := by
  refine ⟨1,fun N hN r r' hr hr' h => ?_⟩
  letI : NeZero N := ⟨by omega⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hRD : Rr N ≤ Dd N := by
    unfold Rr Dd
    exact Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
  have hD : 0 < Dd N := Dd_pos N
  have hA : 0 < max r (Dd N) := hD.trans_le (le_max_right _ _)
  have hB : 0 < max r' (Dd N) := hD.trans_le (le_max_right _ _)
  have hmax : max r' (Dd N) ≤ 2 * max r (Dd N) := by
    apply max_le
    · linarith [(abs_le.mp h).1,le_max_left r (Dd N),le_max_right r (Dd N)]
    · linarith [le_max_right r (Dd N)]
  rw [Qf_eq,Qf_eq]
  have hs : (max r' (Dd N))^2 ≤ 4*(max r (Dd N))^2 := by nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hmax)]
  field_simp
  nlinarith

open Classical in
/-- Greedy ordered choices with a uniform bound on the excluded mass. -/
theorem ordered_sum_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j) (l : ℕ) (E : List ι → Finset ι)
    (η : ℝ) (hη : η ≤ ∑ j, q j) (hE : ∀ pre : List ι, pre.length < l → ∑ j ∈ E pre, q j ≤ η) :
    (∑ j, q j - η) ^ l ≤ ∑ tup : Fin l → ι, (if ∀ s : Fin l,
      tup s ∉ E ((List.ofFn tup).take s) then ∏ s, q (tup s) else 0) := by
  classical
  induction l generalizing E with
  | zero => simp
  | succ l ih =>
    have he (j : ι) : ∀ pre : List ι, pre.length < l → ∑ i ∈ E (j :: pre), q i ≤ η := by
      intro pre hp
      apply hE
      simp
      omega
    let V (j : ι) (tup : Fin l → ι) : ℝ :=
      if ∀ s : Fin l, tup s ∉ E (j :: (List.ofFn tup).take s) then ∏ s, q (tup s) else 0
    have hV (j : ι) : (∑ i, q i - η)^l ≤ ∑ tup : Fin l → ι, V j tup :=
      ih (fun pre => E (j :: pre)) (he j)
    have hsplit : (∑ tup : Fin (l+1) → ι, (if ∀ s : Fin (l+1),
        tup s ∉ E ((List.ofFn tup).take s) then ∏ s, q (tup s) else 0)) =
        ∑ j : ι, ∑ tup : Fin l → ι, (if j ∉ E [] then q j * V j tup else 0) := by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (l+1) => ι)) _ _ (by intro; rfl)]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro tup _
      have hvalid : (∀ s : Fin (l+1), (Fin.cons (α := fun _ : Fin (l+1) => ι) j tup) s ∉ E ((List.ofFn (Fin.cons (α := fun _ : Fin (l+1) => ι) j tup)).take s)) ↔
          j ∉ E [] ∧ ∀ s : Fin l, tup s ∉ E (j :: (List.ofFn tup).take s) := by
        rw [Fin.forall_fin_succ]
        simp [List.ofFn_cons,Fin.val_succ,List.take_succ_cons]
      change (if ∀ s : Fin (l+1), (Fin.cons (α := fun _ : Fin (l+1) => ι) j tup) s ∉
        E ((List.ofFn (Fin.cons (α := fun _ : Fin (l+1) => ι) j tup)).take s) then
          ∏ s, q ((Fin.cons (α := fun _ : Fin (l+1) => ι) j tup) s) else 0) =
        if j ∉ E [] then q j * V j tup else 0
      by_cases h1 : j ∉ E []
      · by_cases h2 : ∀ s : Fin l, tup s ∉ E (j :: (List.ofFn tup).take s)
        · rw [if_pos (hvalid.mpr ⟨h1,h2⟩),if_pos h1]
          simp [V,h2,Fin.prod_univ_succ]
        · rw [if_neg (fun h => h2 (hvalid.mp h).2),if_pos h1]
          simp [V,h2]
      · rw [if_neg (fun h => h1 (hvalid.mp h).1),if_neg h1]
    rw [hsplit,pow_succ']
    have hs : ∑ j, q j - η ≤ ∑ j ∈ (Finset.univ \ E []), q j := by
      have hu := Finset.sum_sdiff (s₁ := E []) (s₂ := Finset.univ) (fun _ _ => Finset.mem_univ _) (f := q)
      have hnil := hE [] (by simp)
      linarith
    calc
      _ ≤ (∑ j ∈ (Finset.univ \ E []), q j) * (∑ i, q i - η)^l :=
          mul_le_mul_of_nonneg_right hs (pow_nonneg (sub_nonneg.mpr hη) _)
      _ = ∑ j ∈ (Finset.univ \ E []), q j * (∑ i, q i - η)^l := by rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ (Finset.univ \ E []), q j * ∑ tup : Fin l → ι, V j tup :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hV j) (hq j)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sdiff_eq_filter,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp_all

end VPFPChaos.Stops

namespace VPFPChaos.Stops

/-- A mesh interval with left endpoint strictly before a positive time. -/
private theorem previous_mesh {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    ∃ m : ℕ, (m:ℝ)*δ < u ∧ u ≤ (m+1:ℝ)*δ := by
  let j : ℕ := ⌈u/δ⌉₊
  have hj : 1 ≤ j := Nat.ceil_pos.mpr (div_pos hu hδ)
  have hl : ((j-1:ℕ):ℝ) < u/δ := Nat.lt_ceil.mp (by omega)
  have hh : u/δ ≤ j := Nat.le_ceil _
  refine ⟨j-1,(lt_div_iff₀ hδ).mp hl,?_⟩
  rw [show ((j-1:ℕ):ℝ)+1 = (j:ℝ) by exact_mod_cast Nat.sub_add_cancel hj]
  exact (div_le_iff₀ hδ).mp hh

variable {I : Interaction} (D : ExitData I)

private theorem previous_stop_mesh (p : Samp (UH D.N) D.N) {δ : ℝ}
    (hδ : 0 < δ) (hp : 0 < D.z1 p) (hT : D.z1 p ≤ D.T) :
    ∃ m : ℕ, (m:ℝ) ≤ (D.T:ℝ)/δ ∧
      (((m:ℝ)*δ).toNNReal : ℝ≥0∞) < D.z1 p ∧
      ((D.z1 p).toNNReal:ℝ) - ((m:ℝ)*δ).toNNReal ≤ δ := by
  have hfin : D.z1 p ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
  have he : ((D.z1 p).toNNReal:ℝ≥0∞) = D.z1 p := ENNReal.coe_toNNReal hfin
  have hpos : 0 < (D.z1 p).toNNReal := by
    exact ENNReal.coe_pos.mp (he.symm ▸ hp)
  obtain ⟨m,hm,hm'⟩ := previous_mesh (NNReal.coe_pos.mpr hpos) hδ
  have hmc : (((m:ℝ)*δ).toNNReal:ℝ) = (m:ℝ)*δ := Real.coe_toNNReal _ (by positivity)
  have ht : (D.z1 p).toNNReal ≤ D.T := ENNReal.coe_le_coe.mp (he.symm ▸ hT)
  refine ⟨m,(le_div_iff₀ hδ).mpr (hm.le.trans (by exact_mod_cast ht)),?_,?_⟩
  · rw [← he]
    apply ENNReal.coe_lt_coe.mpr
    apply NNReal.coe_lt_coe.mp
    rw [hmc]
    exact hm
  · rw [hmc]
    linarith

/-- Pair distances move at most twice the bounded original speed before the stop. -/
theorem rd_move : ∀ᵐ p ∂D.P, ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) ≤ D.z1 p → ∀ i j : Fin D.N,
    |rd I.geom (D.Zr t p i).1 (D.Zr t p j).1 - rd I.geom (D.Zr s p i).1 (D.Zr s p j).1| ≤
      2 * ((t : ℝ) - s) * D.M * Real.sqrt (Lg D.N) := by
  filter_upwards [D.hZ.position] with p hpos
  intro s t hst ht i j
  let v (k : Fin D.N) (u : ℝ) := (D.Zr u.toNNReal p k).2
  have hc (k : Fin D.N) : Continuous (v k) := by
    unfold v
    exact continuous_snd.comp ((continuous_apply k).comp ((D.hZ.cont p).comp continuous_real_toNNReal))
  have hvi (k : Fin D.N) : (D.Zr t p k).1-(D.Zr s p k).1 = ∫ u in (s:ℝ)..(t:ℝ), v k u := by
    rw [hpos t k,hpos s k]
    change _ = _
    have he := intervalIntegral.integral_add_adjacent_intervals
        ((hc k).intervalIntegrable (μ:=volume) 0 (s:ℝ)) ((hc k).intervalIntegrable (μ:=volume) (s:ℝ) (t:ℝ))
    change (D.Zr 0 p k).1 + (∫ u in (0:ℝ)..(t:ℝ),v k u) -
      ((D.Zr 0 p k).1 + ∫ u in (0:ℝ)..(s:ℝ),v k u) = _
    rw [← he]
    abel
  have hd : ((D.Zr t p i).1-(D.Zr t p j).1)-((D.Zr s p i).1-(D.Zr s p j).1) =
      ∫ u in (s:ℝ)..(t:ℝ), v i u-v j u := by
    rw [intervalIntegral.integral_sub ((hc i).intervalIntegrable _ _) ((hc j).intervalIntegrable _ _),
      ← hvi i,← hvi j]
    abel
  -- The endpoint t may be the stop, but a single endpoint is null.
  have hbound : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc (s:ℝ) (t:ℝ) →
      ‖v i u-v j u‖ ≤ 2*D.M*Real.sqrt (Lg D.N) := by
    filter_upwards [(Set.countable_singleton (t : ℝ)).ae_notMem volume] with u hut hu
    have hu0 : 0 ≤ u := s.2.trans hu.1.le
    have hult : u < t := lt_of_le_of_ne hu.2 (fun h => hut (by simpa using h))
    have hu' : ((u.toNNReal:ℝ≥0):ℝ≥0∞) < D.z1 p := by
      refine (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp ?_)).trans_le ht
      rwa [Real.coe_toNNReal _ hu0]
    have hg := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p u.toNNReal hu'
    have he : v i u-v j u =
      (v i u-B0eff I.geom p.1.2)-(v j u-B0eff I.geom p.1.2) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (by
      have hi := (hg.2.1 i).le
      have hj := (hg.2.1 j).le
      change ‖v i u-B0eff I.geom p.1.2‖ ≤ _ at hi
      change ‖v j u-B0eff I.geom p.1.2‖ ≤ _ at hj
      linarith)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=2*D.M*Real.sqrt (Lg D.N))
      (f:=fun u => v i u-v j u) (by
        simpa only [Set.uIoc_of_le (NNReal.coe_le_coe.mpr hst)] using hbound)
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hI
  have hLip := (Metric.lipschitz_infDist_pt I.geom.periods).dist_le_mul
      ((D.Zr t p i).1-(D.Zr t p j).1) ((D.Zr s p i).1-(D.Zr s p j).1)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at hLip
  change |rd I.geom (D.Zr t p i).1 (D.Zr t p j).1 -
    rd I.geom (D.Zr s p i).1 (D.Zr s p j).1| ≤ _
  rw [hd] at hLip
  exact hLip.trans (by convert hI using 1 <;> ring)

end VPFPChaos.Stops

namespace VPFPChaos.Stops

variable {I : Interaction} (D : ExitData I)

private theorem two_le_of_stop_pos (p : Samp (UH D.N) D.N) (hp : 0 < D.z1 p) :
    2 ≤ D.N := by
  by_contra! h
  have hN := NeZero.ne D.N
  have hN1 : D.N = 1 := by omega
  have h0 : ((0:ℝ≥0):ℝ≥0∞) < D.z1 p := by simpa using hp
  let i : Fin D.N := ⟨0,by omega⟩
  have hg := (good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p 0 h0).2.1 i
  have hL : Lg D.N = 0 := by rw [Lg,hN1]; simp
  rw [hL,Real.sqrt_zero,mul_zero] at hg
  exact not_lt_of_ge (norm_nonneg _) hg

private theorem distance_step_pos (p : Samp (UH D.N) D.N) (hp : 0 < D.z1 p) :
    0 < Rr D.N / (10*D.M*Real.sqrt (Lg D.N)) := by
  have hN : (1:ℝ) < D.N := by exact_mod_cast (show 1 < D.N from two_le_of_stop_pos D p hp)
  have hL : 0 < Lg D.N := Real.log_pos hN
  exact div_pos (Rr_pos_aux _) (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le D.hM)) (Real.sqrt_pos.2 hL))

/-- Row-sum exit is witnessed at the preceding mesh point. -/
theorem exitQ_mesh (hN : Classical.choose Qf_move ≤ D.N) : ∀ᵐ p ∂D.P, 0 < D.z1 p → D.z1 p ≤ D.T →
    BadQ I.geom D.N D.A (D.Zr (D.z1 p).toNNReal p) →
      ∃ m : ℕ, (m : ℝ) ≤ D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N))) ∧
        ((((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        ∃ i, D.A / 4 ≤ Qi I.geom D.N (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p) i := by
  filter_upwards [rd_move D] with p hp
  intro hpos ht hex
  let δ := Rr D.N / (10*D.M*Real.sqrt (Lg D.N))
  have hδ : 0 < δ := distance_step_pos D p hpos
  obtain ⟨m,hm,hm',hm''⟩ := previous_stop_mesh D p hδ hpos ht
  have hfin : D.z1 p ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have he : ((D.z1 p).toNNReal:ℝ≥0∞) = D.z1 p := ENNReal.coe_toNNReal hfin
  have hst : ((m:ℝ)*δ).toNNReal ≤ (D.z1 p).toNNReal :=
    ENNReal.coe_le_coe.mp (he.symm ▸ hm'.le)
  have hscale : 2*δ*D.M*Real.sqrt (Lg D.N) = Rr D.N / 5 := by
    have hden : 10*D.M*Real.sqrt (Lg D.N) ≠ 0 := by
      intro hz
      simp [δ,hz] at hδ
    have hM0 : D.M ≠ 0 := by linarith [D.hM]
    have hL0 : Real.sqrt (Lg D.N) ≠ 0 := fun h => hden (by rw [h,mul_zero])
    dsimp [δ]
    field_simp [hM0,hL0]
    <;> ring
  obtain ⟨i,hi⟩ := hex
  refine ⟨m,hm,hm',i,?_⟩
  have hrow (j : Fin D.N) : Qf D.N (rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1)
    ≤ 4 * Qf D.N (rd I.geom (D.Zr ((m:ℝ)*δ).toNNReal p i).1 (D.Zr ((m:ℝ)*δ).toNNReal p j).1) := by
    apply Classical.choose_spec Qf_move D.N hN _ _ (rd_nonneg _ _ _) (rd_nonneg _ _ _)
    refine (hp _ _ hst he.le i j).trans ?_
    rw [← hscale]
    gcongr
    exact D.hM.trans' zero_le_one
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin D.N))) => hrow j)
  rw [← Finset.mul_sum] at hsum
  unfold Qi at hi ⊢
  have hs := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg D.N))
  change D.A/4 ≤ (D.N:ℝ)⁻¹ * ∑ j, Qf D.N (rd I.geom (D.Zr ((m:ℝ)*δ).toNNReal p i).1 (D.Zr ((m:ℝ)*δ).toNNReal p j).1)
  nlinarith

/-- An exit from matching is witnessed by two neighbours within 2R at the preceding mesh point. -/
theorem exitM_mesh : ∀ᵐ p ∂D.P, 0 < D.z1 p → D.z1 p ≤ D.T → BadM I.geom D.N (D.Zr (D.z1 p).toNNReal p) →
    ∃ m : ℕ, (m : ℝ) ≤ D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N))) ∧
      ((((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
      ∃ i j j' : Fin D.N, j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧
        rd I.geom (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p i).1
          (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p j).1 ≤ 2 * Rr D.N ∧
        rd I.geom (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p i).1
          (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p j').1 ≤ 2 * Rr D.N := by
  filter_upwards [rd_move D] with p hp
  intro hpos ht hex
  let δ := Rr D.N / (10*D.M*Real.sqrt (Lg D.N))
  have hδ : 0 < δ := distance_step_pos D p hpos
  obtain ⟨m,hm,hm',hm''⟩ := previous_stop_mesh D p hδ hpos ht
  have hfin : D.z1 p ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have he : ((D.z1 p).toNNReal:ℝ≥0∞) = D.z1 p := ENNReal.coe_toNNReal hfin
  have hst : ((m:ℝ)*δ).toNNReal ≤ (D.z1 p).toNNReal :=
    ENNReal.coe_le_coe.mp (he.symm ▸ hm'.le)
  have hscale : 2*δ*D.M*Real.sqrt (Lg D.N) = Rr D.N / 5 := by
    have hden : 10*D.M*Real.sqrt (Lg D.N) ≠ 0 := by intro hz; simp [δ,hz] at hδ
    have hM0 : D.M ≠ 0 := by linarith [D.hM]
    have hL0 : Real.sqrt (Lg D.N) ≠ 0 := fun h => hden (by rw [h,mul_zero])
    dsimp [δ]
    field_simp [hM0,hL0]
    <;> ring
  have hmpos : 0 ≤ D.M := zero_le_one.trans D.hM
  have hΔ (i j : Fin D.N) : |rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 -
    rd I.geom (D.Zr ((m:ℝ)*δ).toNNReal p i).1 (D.Zr ((m:ℝ)*δ).toNNReal p j).1| ≤ Rr D.N/5 := by
    refine (hp _ _ hst he.le i j).trans ?_
    rw [← hscale]
    gcongr
  obtain ⟨i,j,j',hji,hj'i,hjj',hij,hij'⟩ := hex
  refine ⟨m,hm,hm',i,j,j',hji,hj'i,hjj',?_,?_⟩
  · linarith [(abs_le.mp (hΔ i j)).1,Rr_pos_aux D.N]
  · linarith [(abs_le.mp (hΔ i j')).1,Rr_pos_aux D.N]

end VPFPChaos.Stops

namespace VPFPChaos.Stops

variable {I : Interaction}

private theorem marks_mass_le_one (D : ExitData I) : D.ν Set.univ ≤ 1 := by
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  unfold ExitData.ν nuH
  rw [Measure.map_apply (by
    exact (measurable_thetaInit I D.N).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))) MeasurableSet.univ]
  rw [preimage_univ,← Set.univ_prod_univ,Measure.prod_prod]
  have hm : ((unifBall : Measure Pos).prod unifBall) univ = 1 := measure_univ
  rw [hm,mul_one]
  exact (Measure.le_iff'.mp Measure.restrict_le_self _).trans_eq measure_univ

private theorem noise_eval_mass (D : ExitData I) (i : Fin D.N) {A : Set C(ℝ≥0, Pos)}
    (hA : MeasurableSet A) : D.P {p | p.2 i ∈ A} ≤ D.W A := by
  haveI := D.hW.isProbabilityMeasure
  have he : {p : Samp (UH D.N) D.N | p.2 i ∈ A} = univ ×ˢ (Function.eval i ⁻¹' A) := by ext p; simp
  rw [he,ExitData.P,Pr,Measure.prod_prod, (measurePreserving_eval (fun _ : Fin D.N => D.W) i).measure_preimage hA.nullMeasurableSet]
  calc _ ≤ 1 * D.W A := by
         rw [mul_comm (D.ν univ),mul_comm (1:ℝ≥0∞)]
         exact mul_le_mul_right (marks_mass_le_one D) _
       _ = _ := one_mul _

private theorem exp_mesh_tail (c C T0 : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hT : 0 ≤ T0) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → (T0+1)*C*(n:ℝ)^4 * Real.exp (-c*(n:ℝ)^3) ≤ (n:ℝ)^(-(10:ℝ)) := by
  have H : Tendsto (fun n : ℕ => (T0+1)*C*((n:ℝ)^(14:ℝ) * Real.exp (-c*(n:ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 14 c hc).const_mul ((T0+1)*C)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 (H.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨max n0 1,fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from (le_max_right _ _).trans hn)
  have hnpos : (0:ℝ) < n := zero_lt_one.trans_le hn1
  have hN := hn0 n ((le_max_left _ _).trans hn)
  have hcub : (n:ℝ) ≤ (n:ℝ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg (n:ℝ))]
  have hh : Real.exp (-c*(n:ℝ)^3) ≤ Real.exp (-c*n) := Real.exp_le_exp.mpr (by nlinarith)
  have hR : ((T0+1)*C*(n:ℝ)^14 * Real.exp (-c*n)) ≤ 1 := by
    have hP : (n:ℝ)^(14:ℝ) = (n:ℝ)^(14:ℕ) := by norm_num [Real.rpow_natCast]
    change (T0+1)*C*((n:ℝ)^(14:ℝ) * Real.exp (-c*n)) < 1 at hN
    rw [hP] at hN
    linarith
  rw [Real.rpow_neg hnpos.le]
  norm_num
  change _ ≤ ((n:ℝ)^(10:ℕ))⁻¹
  rw [← one_div, le_div_iff₀ (pow_pos hnpos 10)]
  calc
    _ ≤ (T0+1)*C*(n:ℝ)^4 * Real.exp (-c*n) * (n:ℝ)^10 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hh) (by positivity)) (by positivity)
    _ = (T0+1)*C*(n:ℝ)^14 * Real.exp (-c*n) := by ring
    _ ≤ 1 := hR

/-- The exceptional Brownian oscillations on all velocity mesh intervals have
a super-polynomially small union bound. -/
theorem noise_event : ∃ C : ℝ, ∀ T0 : ℝ≥0, ∃ N0 : ℕ, ∀ D : ExitData I, D.T ≤ T0 → N0 ≤ D.N →
    D.P {p | ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(10 : ℝ))) := by
  obtain ⟨Cw,hCw,hW⟩ := wiener_osc_tail_uniform
  let r := 1/Real.sqrt (2*I.σ)
  have hr : 0 < r := by dsimp [r]; exact one_div_pos.mpr (Real.sqrt_pos.2 (mul_pos (by norm_num) I.σ_pos))
  let c := r^2/Cw
  have hc : 0 < c := div_pos (sq_pos_of_pos hr) (zero_lt_one.trans_le hCw)
  refine ⟨1,fun T0 => ?_⟩
  obtain ⟨N0,hN0⟩ := exp_mesh_tail c Cw T0 hc (zero_le_one.trans hCw) T0.2
  refine ⟨N0,fun D hT hN => ?_⟩
  let h : ℝ := (D.N:ℝ)^(-(3:ℝ))
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hh : 0 < h := Real.rpow_pos_of_pos hn _
  let L := ⌊(T0:ℝ)*(D.N:ℝ)^3⌋₊ + 1
  let A (m : ℕ) (i : Fin D.N) : Set (Samp (UH D.N) D.N) :=
    {p | r ≤ oscSup (((m:ℝ)*h).toNNReal) h.toNNReal (p.2 i)}
  have hB : ∀ m i, D.P (A m i) ≤ ENNReal.ofReal (Cw*Real.exp (-c*(D.N:ℝ)^3)) := by
    intro m i
    let S : Set C(ℝ≥0, Pos) := {w | r ≤ oscSup (((m:ℝ)*h).toNNReal) h.toNNReal w}
    change D.P {p | p.2 i ∈ S} ≤ _
    refine (noise_eval_mass D i (measurableSet_le measurable_const (measurable_oscSup _ _))).trans ?_
    have ht := hW D.W D.hW (((m:ℝ)*h).toNNReal) h.toNNReal r (Real.toNNReal_pos.mpr hh) hr
    change D.W S ≤ _ at ht
    have heq : -(r^2)/(Cw*(h.toNNReal:ℝ)) = -c*(D.N:ℝ)^3 := by
      rw [Real.coe_toNNReal _ hh.le]
      dsimp [h,c]
      rw [Real.rpow_neg hn.le]
      norm_num
      change -(r^2)/(Cw*((D.N:ℝ)^3)⁻¹) = _
      field_simp [hn.ne',(zero_lt_one.trans_le hCw).ne']
    rw [heq] at ht
    exact ht
  have hsub : {p : Samp (UH D.N) D.N | ∃ (m : ℕ) (i : Fin D.N), (m:ℝ) ≤ (D.T:ℝ)*(D.N:ℝ)^3 ∧
    r ≤ oscSup (((m:ℝ)*h).toNNReal) h.toNNReal (p.2 i)} ⊆
      ⋃ m ∈ Finset.range L, ⋃ i : Fin D.N, A m i := by
    intro p hp
    obtain ⟨m,i,hm,hi⟩ := hp
    have hm' : (m:ℝ) ≤ (T0:ℝ)*(D.N:ℝ)^3 := hm.trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hT) (by positivity))
    refine Set.mem_iUnion.2 ⟨m,Set.mem_iUnion.2 ⟨?_,Set.mem_iUnion.2 ⟨i,hi⟩⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hm'))
  have hsum : D.P (⋃ m ∈ Finset.range L, ⋃ i : Fin D.N, A m i) ≤
      (L:ℝ≥0∞)*(D.N:ℝ≥0∞)* ENNReal.ofReal (Cw*Real.exp (-c*(D.N:ℝ)^3)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => (measure_iUnion_fintype_le D.P (A m)).trans
      (Finset.sum_le_sum fun i _ => hB m i)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hL : (L:ℝ) ≤ (T0+1:ℝ)*(D.N:ℝ)^3 := by
    dsimp [L]
    rw [Nat.cast_add,Nat.cast_one]
    have hfloor := Nat.floor_le (show 0 ≤ (T0:ℝ)*(D.N:ℝ)^3 by positivity)
    have hn1 : (1:ℝ) ≤ D.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D.N)
    nlinarith [show (1:ℝ) ≤ (D.N:ℝ)^3 by exact one_le_pow₀ hn1]
  refine (measure_mono hsub).trans (hsum.trans ?_)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),one_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((T0:ℝ)+1)*(D.N:ℝ)^3*D.N*(Cw*Real.exp (-c*(D.N:ℝ)^3)) := by gcongr
    _ = (T0+1:ℝ)*Cw*(D.N:ℝ)^4*Real.exp (-c*(D.N:ℝ)^3) := by ring
    _ ≤ _ := hN0 D.N hN

end VPFPChaos.Stops

namespace VPFPChaos.Stops

open Asymptotics

variable {I : Interaction}

/-- With the repulsive radius the pre-exit force is bounded by C N² L⁴,
which still gives an o(1) impulse on a mesh of width N⁻³. -/
private theorem force_before_bound (D : ExitData I) (C : ℝ) (hC : 0 ≤ C)
    (hKbound : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ C*dper I.geom x^(-(2:ℝ)))
    (hN : 2 ≤ D.N) (hL : 1 ≤ Lg D.N) {z : Config D.N}
    (hg : Good I.ε I.geom D.N D.M D.A 0 z ∨ ∃ B, Good I.ε I.geom D.N D.M D.A B z)
    (i : Fin D.N) : ‖forceKt D.Kt D.N z i‖ ≤ C*((D.N:ℝ)*Lg D.N^2)^2 := by
  have hn : 0 < (D.N:ℝ) := by exact_mod_cast (show 0 < D.N by omega)
  have hsep : ∀ i j, i ≠ j → rStarE D.N I.ε < rd I.geom (z i).1 (z j).1 := by
    rcases hg with hg | ⟨B,hg⟩ <;> exact hg.1
  have hr := rStarE_pos D.N hN I.ε
  have hi : (rStarE D.N I.ε)⁻¹ ≤ (D.N:ℝ)*Lg D.N^2 := by
    unfold rStarE rStar Lg
    split_ifs
    · rw [inv_inv]
    · rw [inv_inv]
      change (D.N:ℝ)*Lg D.N ≤ (D.N:ℝ)*Lg D.N^2
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ Lg D.N from by linarith)]) hn.le
  let B := C*((D.N:ℝ)*Lg D.N^2)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpair (j : Fin D.N) (hj : j ∈ Finset.univ.erase i) :
      ‖D.Kt ((z i).1-(z j).1)‖ ≤ B := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hd := hsep i j hij
    have hd' : 0 < dper I.geom ((z i).1-(z j).1) := hr.trans hd
    have hnp : (z i).1-(z j).1 ∉ I.geom.periods := by
      intro hmem
      have he := Metric.infDist_zero_of_mem hmem
      change dper I.geom ((z i).1-(z j).1) = 0 at he
      linarith
    have heq := D.hK.eq_off ((z i).1-(z j).1) (fun y hy => by
      have hh := Metric.infDist_le_dist_of_mem (x:=((z i).1-(z j).1)) hy
      rw [dist_eq_norm] at hh
      change rd I.geom (z i).1 (z j).1 ≤ _ at hh
      linarith)
    rw [heq]
    refine (hKbound _ hnp).trans ?_
    rw [Real.rpow_neg hd'.le,Real.rpow_two,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hd'.le)
      ((inv_le_inv₀ hd' hr).mpr hd.le |>.trans hi) 2) hC
  unfold forceKt
  rw [norm_smul,norm_inv,Real.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.univ.erase i, D.Kt ((z i).1-(z j).1)‖ ≤
      ((Finset.univ.erase i).card:ℝ)*B := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum hpair
  have hcard : ((Finset.univ.erase i).card:ℝ) ≤ D.N := by
    exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset (Fin D.N))) (a:=i)).trans_eq
      (by simp)
  calc
    _ ≤ (D.N:ℝ)⁻¹ * (((Finset.univ.erase i).card:ℝ)*B) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ ≤ (D.N:ℝ)⁻¹ * ((D.N:ℝ)*B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB) (inv_nonneg.mpr hn.le)
    _ = B := by field_simp

private theorem eventually_small_force_impulse (C : ℝ) (hC : 0 ≤ C) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 2 ≤ N ∧ 1 ≤ Lg N ∧
      C*((N:ℝ)*Lg N^2)^2 * (N:ℝ)^(- (3:ℝ)) ≤ 1 := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  have hAs := (isLittleO_log_rpow_rpow_atTop (s:=1) 4 one_pos).bound
    (show 0 < 1/(C+1) by positivity)
  have hAs' := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hAs
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 (hlog.and hAs')
  refine ⟨max n0 2,fun N hN => ?_⟩
  obtain ⟨hL,hb⟩ := hn0 N ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨hN2,hL,?_⟩
  change 1 ≤ Lg N at hL
  change ‖Real.log (N:ℝ) ^ (4:ℝ)‖ ≤ (1/(C+1))* ‖(N:ℝ)^(1:ℝ)‖ at hb
  have h4 : Real.log (N:ℝ) ^ (4:ℝ) = Real.log (N:ℝ) ^ (4:ℕ) := by norm_num
  rw [h4,Real.rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hn.le] at hb
  change Lg N ^ 4 ≤ _ at hb
  have hC1 : C * (Lg N)^4 ≤ N := by
    have hb' := mul_le_mul_of_nonneg_left hb hC
    have hCC : C/(C+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      _ ≤ C * (1/(C+1)* (N:ℝ)) := hb'
      _ = (C/(C+1))*(N:ℝ) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hCC hn.le
  rw [Real.rpow_neg hn.le]
  norm_num
  rw [mul_inv_le_iff₀ (by positivity : 0 < (N:ℝ)^3)]
  nlinarith only [mul_le_mul_of_nonneg_left hC1 (sq_nonneg (N:ℝ))]

/-- A speed exit before the horizon is witnessed on the preceding fine mesh
when all the Brownian oscillations on the mesh are small. -/
theorem exitV_mesh : ∃ N0 : ℕ, ∀ T0 : ℝ≥0, ∀ D : ExitData I, D.T ≤ T0 → N0 ≤ D.N →
    ∀ᵐ p ∂D.P, ¬ (∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)) →
      0 < D.z1 p → D.z1 p ≤ D.T → BadV I.geom D.N D.M p.1.2 (D.Zr (D.z1 p).toNNReal p) →
      ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
        ((((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        D.M * Real.sqrt (Lg D.N) - 4 ≤ ‖(D.Zr (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) p i).2‖ := by
  obtain ⟨C,hC,hK⟩ := kernel_bounds I
  obtain ⟨N0,hN0⟩ := eventually_small_force_impulse C hC
  refine ⟨N0,fun _ D _ hN => ?_⟩
  obtain ⟨hN2,hL,himp⟩ := hN0 D.N hN
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  let δ := (D.N:ℝ)^(-(3:ℝ))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hn _
  let B := C*((D.N:ℝ)*Lg D.N^2)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  filter_upwards [D.hZ.velocity] with p hv
  intro hnoise hpos ht hvbad
  obtain ⟨m,hm,hm',hm''⟩ := previous_stop_mesh D p hδ hpos ht
  let s : ℝ≥0 := ((m:ℝ)*δ).toNNReal
  let t := (D.z1 p).toNNReal
  have he := ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top ht)
  have hst : s ≤ t := ENNReal.coe_le_coe.mp (he.symm ▸ hm'.le)
  have hsreal : (s:ℝ) = m*δ := Real.coe_toNNReal _ (by positivity)
  have hδcast : (δ.toNNReal:ℝ) = δ := Real.coe_toNNReal _ hδ.le
  have hmT : (m:ℝ) ≤ (D.T:ℝ)*(D.N:ℝ)^3 := by
    convert hm using 1
    dsimp [δ]
    rw [Real.rpow_neg hn.le]
    norm_num
  obtain ⟨i,hi⟩ := hvbad
  refine ⟨m,i,hmT,hm',?_⟩
  have hnz : ¬ (1/Real.sqrt (2*I.σ) ≤ oscSup s δ.toNNReal (p.2 i)) :=
    fun h => hnoise ⟨m,i,hmT,h⟩
  have htt : t ∈ Icc s (s+δ.toNNReal) := by
    refine ⟨hst,NNReal.coe_le_coe.mp ?_⟩
    change (t:ℝ) ≤ (s:ℝ) + (δ.toNNReal:ℝ)
    rw [hδcast]
    change (t:ℝ)-(s:ℝ) ≤ δ at hm''
    linarith
  have hninc : ‖Real.sqrt (2*I.σ) • (p.2 i t-p.2 i s)‖ ≤ 1 := by
    have hs0 : 0 < Real.sqrt (2*I.σ) := Real.sqrt_pos.2 (mul_pos (by norm_num) I.σ_pos)
    have h := (le_oscSup (w := p.2 i) htt).trans (not_le.mp hnz).le
    rw [norm_smul,Real.norm_of_nonneg hs0.le]
    calc _ ≤ Real.sqrt (2*I.σ)*(1/Real.sqrt (2*I.σ)) := mul_le_mul_of_nonneg_left h hs0.le
         _ = 1 := by field_simp
  let F (u : ℝ) := forceKt D.Kt D.N (D.Zr u.toNNReal p) i
  obtain ⟨L,hLip⟩ := forceKt_lipschitz D.hK D.N
  have hFc : Continuous F := (continuous_apply i).comp (hLip.continuous.comp ((D.hZ.cont p).comp continuous_real_toNNReal))
  have hinte : (D.Zr t p i).2-(D.Zr s p i).2 = (∫ u in (s:ℝ)..(t:ℝ), F u) +
      Real.sqrt (2*I.σ) • (p.2 i t-p.2 i s) := by
    rw [hv t i,hv s i]
    have hcat := intervalIntegral.integral_add_adjacent_intervals ((hFc.intervalIntegrable (μ:=volume) 0 (s:ℝ))) (hFc.intervalIntegrable (μ:=volume) (s:ℝ) (t:ℝ))
    change _ = _
    simp only [F] at hcat
    rw [← hcat]
    rw [smul_sub,smul_sub,smul_sub]
    abel
  have hbound : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc (s:ℝ) (t:ℝ) → ‖F u‖ ≤ B := by
    filter_upwards [(Set.countable_singleton (t:ℝ)).ae_notMem volume] with u hu0 hu
    have hult : u < (t:ℝ) := lt_of_le_of_ne hu.2 (fun h => hu0 (by simpa using h))
    have hu' : ((u.toNNReal:ℝ≥0):ℝ≥0∞) < D.z1 p :=
      (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by rwa [Real.coe_toNNReal _ (s.2.trans hu.1.le)]))).trans_le he.le
    have hg := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p u.toNNReal hu'
    exact force_before_bound D C hC (fun x hx => (hK x hx).1) hN2 hL (Or.inr ⟨p.1.2,hg⟩) i
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=B) (f:=F)
    (by simpa only [uIoc_of_le (NNReal.coe_le_coe.mpr hst)] using hbound)
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hI
  have hI1 : ‖∫ u in (s:ℝ)..(t:ℝ), F u‖ ≤ 1 := hI.trans
    ((mul_le_mul_of_nonneg_left hm'' hB).trans himp)
  have hdiff : ‖(D.Zr t p i).2-(D.Zr s p i).2‖ ≤ 2 := by
    rw [hinte]
    exact (norm_add_le _ _).trans (by linarith)
  have hb := norm_B0eff_le_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p s hm'
  change D.M*Real.sqrt (Lg D.N) ≤ ‖(D.Zr t p i).2 - B0eff I.geom p.1.2‖ at hi
  have h1 := norm_sub_le ((D.Zr t p i).2) (B0eff I.geom p.1.2)
  have h2 := norm_add_le ((D.Zr t p i).2-(D.Zr s p i).2) ((D.Zr s p i).2)
  rw [sub_add_cancel] at h2
  change D.M * Real.sqrt (Lg D.N) - 4 ≤ ‖(D.Zr s p i).2‖
  linarith

end VPFPChaos.Stops
