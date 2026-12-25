module

public import ChaosF.Section3.Proofs.WkKin

/-! # Part F: the fields `fast`, `work`, `triple`, `kinetic`, `row` of `Work.FixedBounds`, from the bounds in the units (prefix `wk_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset
open Classical

variable {N : ℕ}

section Convert

variable {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf : ℝ}

theorem wk_relR (hε : 0 < P.ε) (τ : ℝ) (hτ : τ * (P.ε / P.U) ∈ Icc 0 tf) (i j : Fin A.card) :
    relR (wk_apaths ζ P A γ tf) τ i j =
      ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).1 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).1‖ / P.ε := by
  change ‖P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).1 -
    P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A j)).1‖ = _
  rw [wk_cl_eq hτ, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div]

theorem wk_relV (hU : 0 < P.U) (τ : ℝ) (hτ : τ * (P.ε / P.U) ∈ Icc 0 tf) (i j : Fin A.card) :
    ‖relV (wk_apaths ζ P A γ tf) τ i j‖ =
      ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).2‖ / P.U := by
  change ‖P.U⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).2 -
    P.U⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A j)).2‖ = _
  rw [wk_cl_eq hτ, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hU.le, inv_mul_eq_div]

/-- Change of variables to the time of the units. -/
theorem wk_int_units (hU : 0 < P.U) (hε : 0 < P.ε) (htf : 0 ≤ tf) (F : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..tf, F u = (P.ε / P.U) * ∫ τ in Icc 0 (tf * (P.U / P.ε)), F (τ * (P.ε / P.U)) := by
  have hT : 0 ≤ tf * (P.U / P.ε) := mul_nonneg htf (div_pos hU hε).le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT, wk_integral_time hU hε F, zero_mul]
  have h : (tf * (P.U / P.ε)) * (P.ε / P.U) = tf := by field_simp
  rw [h, ← mul_assoc]
  have h' : (P.ε / P.U) * (P.U / P.ε) = 1 := by field_simp
  rw [h', one_mul]

/-- Pair integrals over `A` as sums over the pairs of the units. -/
theorem wk_pairs (hU : 0 < P.U) (hε : 0 < P.ε) (htf : 0 ≤ tf) (G : ℝ → Fin N → Fin N → ℝ) (c : ℝ)
    (H : ℝ → Fin A.card → Fin A.card → ℝ)
    (hGH : ∀ τ ∈ Icc 0 (tf * (P.U / P.ε)), ∀ i j : Fin A.card, i < j → G (τ * (P.ε / P.U)) (wk_emb A i) (wk_emb A j) = c * H τ i j) :
    pairs (fun _ => A) tf G = (P.ε / P.U) * c * ∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i, ∑ j ∈ Finset.Ioi i, H τ i j := by
  unfold pairs
  rw [wk_int_units hU hε htf, mul_assoc, ← integral_const_mul c]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc (fun τ hτ => ?_)
  dsimp only
  rw [← wk_sum_emb A, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : A.filter (fun l => wk_emb A i < l) = A.filter (fun l => wk_emb A i < l) := rfl
  rw [Finset.mul_sum, ← wk_sum_emb_Ioi A i]
  exact Finset.sum_congr rfl (fun j hj => hGH τ hτ i j (Finset.mem_Ioi.1 hj))

variable [ProfileFamily]

/-- The physical pair force in terms of the dimensionless one. -/
theorem wk_pairF (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (delta : ℝ) (τ : ℝ) (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε))) (i j : Fin A.card) (hij : i ≠ j) :
    Sparse.pairF ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A i) (wk_emb A j) =
      (P.U ^ 2 / P.ε) * dimForce (wk_params N P tf D delta C₀) (relR (wk_apaths ζ P A γ tf) τ i j) := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hm := wk_time_mem hU hε hτ
  have hne : (γ (τ * (P.ε / P.U)) (wk_emb A i)).1 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).1 ≠ 0 := by
    have h := wk_distinct hd (τ * (P.ε / P.U)) (fun h => hij ((wk_emb A).injective h))
    rw [wk_cl_eq hm] at h
    exact sub_ne_zero.2 h
  rw [wk_relR hε τ hm]
  unfold Sparse.pairF
  rw [wk_coreForce_of_ne hne]
  set X := (γ (τ * (P.ε / P.U)) (wk_emb A i)).1 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).1 with hX
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hne
  have hr : 0 ≤ ‖X‖ / P.ε := div_nonneg (norm_nonneg _) hε.le
  have hg0 : 0 ≤ cutG ζ sigmaStar (‖X‖ / P.ε) := by
    rw [← hg]; exact ProfileFamily.nonneg _ _ _ hr
  have hnorm : ‖(P.ε ^ (-2 : ℝ) * cutG ζ sigmaStar (‖X‖ / P.ε)) • (‖X‖⁻¹ • X)‖ =
      P.ε ^ (-2 : ℝ) * cutG ζ sigmaStar (‖X‖ / P.ε) := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one, Real.norm_of_nonneg]
    exact mul_nonneg (Real.rpow_nonneg hε.le _) hg0
  have hdf : dimForce (wk_params N P tf D delta C₀) (‖X‖ / P.ε) =
      charge N / P.ε / P.U ^ 2 * cutG ζ sigmaStar (‖X‖ / P.ε) := by
    unfold dimForce wk_params
    dsimp only
    rw [hg]
  rw [hnorm, hdf, Real.rpow_neg hε.le, Real.rpow_two]
  field_simp

end Convert

/-- The data of one estimate in the units. -/
structure wk_Bounds {n : ℕ} [ProfileFamily] (p : StressParams) (a : StressPaths n) (C : ℝ) : Prop where
  kfast : budgetW p a p.T ≤ C * RepulsiveChaos.logScale p.N * p.lam * (p.k:ℝ) ^ 2
  kwork : growingImpulse p a (fun _ => univ) ≤ C * Real.sqrt p.lam * (p.k:ℝ) ^ 2
  ktriple : budgetB p a p.T ≤ C * RepulsiveChaos.logScale p.N * (p.k:ℝ) ^ 2
  kkin : ∀ u : ℝ, 0 < u → (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
    (if relR a t i j ≤ u then min (‖relV a t i j‖ ^ 2) ‖relV a t i j‖ else 0)) ≤
      C * RepulsiveChaos.logScale p.N * u * (p.k:ℝ) ^ 2

section Fields

variable [ProfileFamily] {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf delta C : ℝ}

theorem wk_s_sq (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (tf' : ℝ) :
    s P N ^ 2 = (wk_params N P tf' D delta C₀).lam * P.U ^ 2 ∧ 0 ≤ s P N := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  refine ⟨?_, Real.sqrt_nonneg _⟩
  have h0 : 0 ≤ charge N / P.ε := by unfold charge; exact div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hε.le
  unfold s
  rw [Real.sq_sqrt h0]
  change charge N / P.ε = charge N / P.ε / P.U ^ 2 * P.U ^ 2
  field_simp

theorem wk_continuous_dimF (hsc : wk_Scaled ζ P A γ tf D delta C₀) (i j : Fin A.card) (hij : i ≠ j) :
    ContinuousOn (fun τ => dimForce (wk_params N P tf D delta C₀) (relR (wk_apaths ζ P A γ tf) τ i j))
      (Icc 0 (tf * (P.U / P.ε))) := by
  have ha := hsc.data
  have hr : ContinuousOn (fun τ => relR (wk_apaths ζ P A γ tf) τ i j) (Icc 0 (tf * (P.U / P.ε))) :=
    ((ha.continuous_x i).sub (ha.continuous_x j)).norm
  exact (dimForce_continuousOn _).comp hr (fun τ hτ => ha.distinct τ hτ i j hij)

theorem wk_continuous_relV (hsc : wk_Scaled ζ P A γ tf D delta C₀) (i j : Fin A.card) :
    ContinuousOn (fun τ => ‖relV (wk_apaths ζ P A γ tf) τ i j‖) (Icc 0 (tf * (P.U / P.ε))) :=
  ((hsc.data.continuous_v i).sub (hsc.data.continuous_v j)).norm

/-- `k` of the units is at most `k`. -/
theorem wk_ksq (hsc : wk_Scaled ζ P A γ tf D delta C₀) : ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2 ≤ P.k ^ 2 :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) hsc.k_le 2

theorem wk_fast_field (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (hsc : wk_Scaled ζ P A γ tf D delta C₀) (hN : 2 ≤ N) (hC : 0 ≤ C)
    (h : budgetW (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) (tf * (P.U / P.ε)) ≤
      C * RepulsiveChaos.logScale N * (wk_params N P tf D delta C₀).lam * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) :
    pairs (fun _ => A) tf (fun u i l => if P.U ≤ ‖(γ u i).2 - (γ u l).2‖ then Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖ else 0) ≤
      C * RepulsiveChaos.logScale N * P.k ^ 2 * s P N ^ 2 := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hL : 0 ≤ RepulsiveChaos.logScale N := le_trans zero_le_one (wk_logScale_one_le hN)
  set p := wk_params N P tf D delta C₀ with hp
  set a := wk_apaths ζ P A γ tf with ha
  rw [wk_pairs hU hε hd.horizon.1 _ (P.U ^ 3 / P.ε)
    (fun τ i j => if 1 ≤ ‖relV a τ i j‖ then dimForce p (relR a τ i j) * ‖relV a τ i j‖ else 0)]
  swap
  · intro τ hτ i j hij
    have hm := wk_time_mem hU hε hτ
    have hF := wk_pairF (D := D) hg hd delta τ hτ i j hij.ne
    have hV := wk_relV (ζ := ζ) (A := A) (γ := γ) hU τ hm i j
    rw [← ha] at hF hV
    rw [← hp] at hF
    have hW : ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).2‖ = P.U * ‖relV a τ i j‖ := by
      rw [hV]; field_simp
    rw [hF, hW]
    by_cases h1 : 1 ≤ ‖relV a τ i j‖
    · rw [if_pos h1, if_pos (le_mul_of_one_le_right hU.le h1)]; ring
    · rw [if_neg h1, if_neg, mul_zero]
      intro h2
      exact h1 (le_of_mul_le_mul_left (by rwa [mul_one]) hU)
  have hI : (∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ ‖relV a τ i j‖ then dimForce p (relR a τ i j) * ‖relV a τ i j‖ else 0)) ≤
      budgetW p a (tf * (P.U / P.ε)) := by
    have hlam : 0 ≤ p.lam := hsc.data.valid.2.2.2.2.2.2.2.1.le
    have hnn : ∀ τ i j, 0 ≤ dimForce p (relR a τ i j) := fun τ i j => dimForce_nonneg hlam (norm_nonneg _)
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun τ => Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => ?_)))) ?_ (Filter.Eventually.of_forall (fun τ => Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => ?_))))
    · show (0:ℝ) ≤ _
      split_ifs
      · exact mul_nonneg (hnn _ _ _) (norm_nonneg _)
      · exact le_rfl
    · refine (ContinuousOn.integrableOn_Icc ?_)
      refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j hj => ?_))
      exact ((wk_continuous_dimF hsc i j (Finset.mem_Ioi.1 hj).ne).mul (wk_continuous_relV hsc i j)).mul
        ((continuous_const.min continuous_id : Continuous (fun x : ℝ => min 1 x)).comp_continuousOn (wk_continuous_relV hsc i j))
    · split_ifs with h1
      · rw [min_eq_left h1, mul_one]
      · exact mul_nonneg (mul_nonneg (hnn _ _ _) (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))
  have hc : 0 ≤ (P.ε / P.U) * (P.U ^ 3 / P.ε) := mul_nonneg (div_pos hε hU).le (div_pos (pow_pos hU 3) hε).le
  refine (mul_le_mul_of_nonneg_left (hI.trans h) hc).trans ?_
  obtain ⟨hs, -⟩ := wk_s_sq (delta := delta) hd tf
  rw [← hp] at hs
  have e : (P.ε / P.U) * (P.U ^ 3 / P.ε) = P.U ^ 2 := by field_simp
  rw [e]
  have h2 : P.U ^ 2 * (C * RepulsiveChaos.logScale N * p.lam * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) =
      (C * RepulsiveChaos.logScale N * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) * s P N ^ 2 := by rw [hs]; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wk_ksq hsc) (mul_nonneg hC hL)) (sq_nonneg _)

theorem wk_sqrt_lam (hd : Work.Data ζ P Δ C₀ D A entry γ tf) :
    Real.sqrt (wk_params N P tf D delta C₀).lam * P.U = s P N := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  change Real.sqrt (charge N / P.ε / P.U ^ 2) * P.U = Real.sqrt (charge N / P.ε)
  have h0 : 0 ≤ charge N / P.ε := by unfold charge; exact div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hε.le
  rw [Real.sqrt_div h0, Real.sqrt_sq hU.le]
  field_simp

theorem wk_work_field (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (hsc : wk_Scaled ζ P A γ tf D delta C₀) (hC : 0 ≤ C)
    (h : growingImpulse (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) (fun _ => univ) ≤
      C * Real.sqrt (wk_params N P tf D delta C₀).lam * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) :
    pairs (fun _ => A) tf (fun u i l => Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖) ≤ C * P.k ^ 2 * P.U * s P N := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  set p := wk_params N P tf D delta C₀ with hp
  set a := wk_apaths ζ P A γ tf with ha
  rw [wk_pairs hU hε hd.horizon.1 _ (P.U ^ 3 / P.ε) (fun τ i j => dimForce p (relR a τ i j) * ‖relV a τ i j‖)]
  swap
  · intro τ hτ i j hij
    have hm := wk_time_mem hU hε hτ
    have hF := wk_pairF (D := D) hg hd delta τ hτ i j hij.ne
    have hV := wk_relV (ζ := ζ) (A := A) (γ := γ) hU τ hm i j
    rw [← ha] at hF hV
    rw [← hp] at hF
    have hW : ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).2‖ = P.U * ‖relV a τ i j‖ := by
      rw [hV]; field_simp
    rw [hF, hW]; ring
  have hI : (∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a τ i j) * ‖relV a τ i j‖) =
      growingImpulse p a (fun _ => univ) := by
    change _ = ∫ τ in Icc 0 (tf * (P.U / P.ε)), _
    refine setIntegral_congr_fun measurableSet_Icc (fun τ _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl))
    ext j
    simp
  have hc : 0 ≤ (P.ε / P.U) * (P.U ^ 3 / P.ε) := mul_nonneg (div_pos hε hU).le (div_pos (pow_pos hU 3) hε).le
  rw [hI]
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  have e : (P.ε / P.U) * (P.U ^ 3 / P.ε) = P.U ^ 2 := by field_simp
  have hs := wk_sqrt_lam (delta := delta) (tf := tf) hd
  rw [← hp] at hs
  rw [e]
  have h2 : P.U ^ 2 * (C * Real.sqrt p.lam * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) =
      (C * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) * P.U * s P N := by rw [← hs]; ring
  rw [h2]
  have h3 : C * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2 ≤ C * P.k ^ 2 := mul_le_mul_of_nonneg_left (wk_ksq hsc) hC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hU.le) (Real.sqrt_nonneg _)

theorem wk_triple_field (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (hsc : wk_Scaled ζ P A γ tf D delta C₀) (hN : 2 ≤ N) (hC : 0 ≤ C)
    (h : budgetB (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) (tf * (P.U / P.ε)) ≤
      C * RepulsiveChaos.logScale N * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) :
    ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ l ∈ A.erase i,
      Sparse.pairF ζ P.ε (γ u) i l * Sparse.mu (‖(γ u i).1 - (γ u j).1‖ / P.ε) ≤ C * RepulsiveChaos.logScale N * P.k ^ 2 * P.U := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hL : 0 ≤ RepulsiveChaos.logScale N := le_trans zero_le_one (wk_logScale_one_le hN)
  set p := wk_params N P tf D delta C₀ with hp
  set a := wk_apaths ζ P A γ tf with ha
  have hlam : 0 ≤ p.lam := hsc.data.valid.2.2.2.2.2.2.2.1.le
  rw [wk_int_units hU hε hd.horizon.1]
  let G : ℝ → ℝ := fun τ => ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j), (1 + relR a τ i j)⁻¹) *
    (∑ l ∈ univ.filter (fun l => i ≠ l), dimForce p (relR a τ i l))
  have h1 : (∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ l ∈ A.erase i,
      Sparse.pairF ζ P.ε (γ (τ * (P.ε / P.U))) i l * Sparse.mu (‖(γ (τ * (P.ε / P.U)) i).1 - (γ (τ * (P.ε / P.U)) j).1‖ / P.ε)) =
      (P.U ^ 2 / P.ε) * ∫ τ in Icc 0 (tf * (P.U / P.ε)), G τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun τ hτ => ?_)
    have hm := wk_time_mem hU hε hτ
    dsimp only [G]
    rw [← wk_sum_emb A, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← wk_sum_emb_ne A i, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← wk_sum_emb_ne A i, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hF := wk_pairF (D := D) hg hd delta τ hτ i l (Finset.mem_filter.1 hl).2
    have hR := wk_relR (ζ := ζ) (A := A) (γ := γ) hε τ hm i j
    rw [← ha] at hF hR
    rw [← hp] at hF
    rw [hF, hR]
    unfold Sparse.mu
    ring
  have h2 : (∫ τ in Icc 0 (tf * (P.U / P.ε)), G τ) ≤ budgetB p a (tf * (P.U / P.ε)) := by
    have hnn : ∀ τ i j, 0 ≤ dimForce p (relR a τ i j) := fun τ i j => dimForce_nonneg hlam (norm_nonneg _)
    have hmu : ∀ τ i j, 0 ≤ (1 + relR a τ i j)⁻¹ := fun τ i j => by
      have : 0 ≤ relR a τ i j := norm_nonneg _
      positivity
    have hmu' : ∀ τ i j, 0 ≤ stressMu (relR a τ i j) := fun τ i j =>
      (hmu τ i j).trans (wk_mu_le_stressMu (norm_nonneg _))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun τ => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (Finset.sum_nonneg (fun j _ => hmu τ i j)) (Finset.sum_nonneg (fun j _ => hnn τ i j))))) ?_
      (Filter.Eventually.of_forall (fun τ => Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum (fun j _ => wk_mu_le_stressMu (norm_nonneg _))) (Finset.sum_nonneg (fun j _ => hnn τ i j)))))
    refine ContinuousOn.integrableOn_Icc ?_
    refine continuousOn_finsetSum _ (fun i _ => (continuousOn_finsetSum _ (fun j _ => ?_)).mul
      (continuousOn_finsetSum _ (fun l hl => wk_continuous_dimF hsc i l (Finset.mem_filter.1 hl).2)))
    have hmuc : Continuous stressMu := by
      unfold stressMu
      refine (continuous_const.add ((smoothSwitch_continuous.comp (continuous_id.sub continuous_const)).mul
        (continuous_id.sub continuous_const))).inv₀ (fun r => ?_)
      have h := smoothSwitch_mem_Icc (r - 1)
      rcases le_total r 1 with h1 | h1
      · have : smoothSwitch (r - 1) = 0 := by unfold smoothSwitch; rw [if_pos (by linarith)]
        change 1 + smoothSwitch (r - 1) * (r - 1) ≠ 0
        rw [this]; norm_num
      · have := mul_nonneg h.1 (show (0:ℝ) ≤ r - 1 by linarith)
        change 1 + smoothSwitch (r - 1) * (r - 1) ≠ 0
        exact (show (0:ℝ) < 1 + smoothSwitch (r - 1) * (r - 1) by linarith).ne'
    have hr : ContinuousOn (fun τ => relR a τ i j) (Icc 0 (tf * (P.U / P.ε))) :=
      ((hsc.data.continuous_x i).sub (hsc.data.continuous_x j)).norm
    exact hmuc.comp_continuousOn hr
  rw [h1]
  have hc : 0 ≤ (P.ε / P.U) * (P.U ^ 2 / P.ε) := mul_nonneg (div_pos hε hU).le (div_pos (pow_pos hU 2) hε).le
  have e : (P.ε / P.U) * (P.U ^ 2 / P.ε) = P.U := by field_simp
  rw [← mul_assoc, e]
  refine (mul_le_mul_of_nonneg_left (h2.trans h) hU.le).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wk_ksq hsc) (mul_nonneg hC hL)) hU.le

theorem wk_kinetic_field (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (hsc : wk_Scaled ζ P A γ tf D delta C₀) (hN : 2 ≤ N) (hC : 0 ≤ C)
    (h : ∀ u : ℝ, 0 < u → (∫ t in Icc 0 (tf * (P.U / P.ε)), ∑ i, ∑ j ∈ Finset.Ioi i,
      (if relR (wk_apaths ζ P A γ tf) t i j ≤ u then min (‖relV (wk_apaths ζ P A γ tf) t i j‖ ^ 2) ‖relV (wk_apaths ζ P A γ tf) t i j‖ else 0)) ≤
      C * RepulsiveChaos.logScale N * u * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) :
    ∀ R, P.ε ≤ R → pairs (fun _ => A) tf (fun u i l => if ‖(γ u i).1 - (γ u l).1‖ ≤ R then
      min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.U * ‖(γ u i).2 - (γ u l).2‖) else 0) ≤ C * RepulsiveChaos.logScale N * P.k ^ 2 * P.U * R := by
  intro R hR
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hL : 0 ≤ RepulsiveChaos.logScale N := le_trans zero_le_one (wk_logScale_one_le hN)
  have hR0 : 0 < R := lt_of_lt_of_le hε hR
  set a := wk_apaths ζ P A γ tf with ha
  rw [wk_pairs hU hε hd.horizon.1 _ (P.U ^ 2) (fun τ i j => if relR a τ i j ≤ R / P.ε then
    min (‖relV a τ i j‖ ^ 2) ‖relV a τ i j‖ else 0)]
  swap
  · intro τ hτ i j hij
    have hm := wk_time_mem hU hε hτ
    have hV := wk_relV (ζ := ζ) (A := A) (γ := γ) hU τ hm i j
    have hr := wk_relR (ζ := ζ) (A := A) (γ := γ) hε τ hm i j
    rw [← ha] at hV hr
    have hW : ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).2‖ = P.U * ‖relV a τ i j‖ := by
      rw [hV]; field_simp
    have hX : ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).1 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).1‖ = relR a τ i j * P.ε := by
      rw [hr]; field_simp
    have hiff : relR a τ i j * P.ε ≤ R ↔ relR a τ i j ≤ R / P.ε := (le_div_iff₀ hε).symm
    have hmin : min ((P.U * ‖relV a τ i j‖) ^ 2) (P.U * (P.U * ‖relV a τ i j‖)) =
        P.U ^ 2 * min (‖relV a τ i j‖ ^ 2) ‖relV a τ i j‖ := by
      rw [mul_min_of_nonneg _ _ (sq_nonneg P.U), mul_pow]
      congr 1; ring
    rw [hW, hX, hmin]
    simp only [hiff, mul_ite, mul_zero]
  have hc : 0 ≤ (P.ε / P.U) * P.U ^ 2 := mul_nonneg (div_pos hε hU).le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (h (R / P.ε) (div_pos hR0 hε)) hc).trans ?_
  have e : (P.ε / P.U) * P.U ^ 2 * (C * RepulsiveChaos.logScale N * (R / P.ε) * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) =
      (C * RepulsiveChaos.logScale N * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) * P.U * R := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wk_ksq hsc) (mul_nonneg hC hL)) hU.le) hR0.le

theorem wk_row_field (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (hsc : wk_Scaled ζ P A γ tf D delta C₀) (hC : 0 ≤ C) (e : ℝ) (hL : 0 ≤ RepulsiveChaos.logScale N)
    (ρ : ℝ)
    (h : (∫ t in Icc 0 (tf * (P.U / P.ε)), ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j),
        (if ρ ≤ relR (wk_apaths ζ P A γ tf) t i j then (1 + relR (wk_apaths ζ P A γ tf) t i j)⁻¹ else 0)) ^ 2) ≤
      C * RepulsiveChaos.logScale N ^ e * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2 / (wk_params N P tf D delta C₀).lam) :
    ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, (∑ l ∈ (A.erase i).filter (fun l => ρ * P.ε ≤ ‖(γ u i).1 - (γ u l).1‖),
      Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ^ 2 ≤ C * RepulsiveChaos.logScale N ^ e * P.k ^ 2 * P.U * (P.ε / s P N ^ 2) := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  set a := wk_apaths ζ P A γ tf with ha
  set p := wk_params N P tf D delta C₀ with hp
  have hlam : 0 < p.lam := hsc.data.valid.2.2.2.2.2.2.2.1
  rw [wk_int_units hU hε hd.horizon.1]
  have h1 : (∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i ∈ A, (∑ l ∈ (A.erase i).filter (fun l => ρ * P.ε ≤
        ‖(γ (τ * (P.ε / P.U)) i).1 - (γ (τ * (P.ε / P.U)) l).1‖),
        Sparse.mu (‖(γ (τ * (P.ε / P.U)) i).1 - (γ (τ * (P.ε / P.U)) l).1‖ / P.ε)) ^ 2) =
      ∫ t in Icc 0 (tf * (P.U / P.ε)), ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j),
        (if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc (fun τ hτ => ?_)
    have hm := wk_time_mem hU hε hτ
    rw [← wk_sum_emb A]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    rw [Finset.sum_filter, ← wk_sum_emb_ne A i]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hr := wk_relR (ζ := ζ) (A := A) (γ := γ) hε τ hm i j
    rw [← ha] at hr
    have hX : ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).1 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).1‖ = relR a τ i j * P.ε := by
      rw [hr]; field_simp
    have hdiv : relR a τ i j * P.ε / P.ε = relR a τ i j := by field_simp
    have hiff : ρ * P.ε ≤ relR a τ i j * P.ε ↔ ρ ≤ relR a τ i j := mul_le_mul_iff_left₀ hε
    rw [hX]
    unfold Sparse.mu
    rw [hdiv]
    simp only [hiff]
  rw [h1]
  refine (mul_le_mul_of_nonneg_left h (div_pos hε hU).le).trans ?_
  obtain ⟨hs, -⟩ := wk_s_sq (delta := delta) hd tf
  rw [← hp] at hs
  have e2 : (P.ε / P.U) * (C * RepulsiveChaos.logScale N ^ e * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2 / p.lam) =
      (C * RepulsiveChaos.logScale N ^ e * ((⌊P.k⌋₊ : ℕ) : ℝ) ^ 2) * P.U * (P.ε / s P N ^ 2) := by
    rw [hs]; field_simp
  rw [e2]
  have hs0 : 0 ≤ P.ε / s P N ^ 2 := div_nonneg hε.le (sq_nonneg _)
  have hCL : 0 ≤ C * RepulsiveChaos.logScale N ^ e := mul_nonneg hC (Real.rpow_nonneg hL _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wk_ksq hsc) hCL) hU.le) hs0

end Fields

end ChaosF.Proofs
