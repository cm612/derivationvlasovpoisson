module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase06

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_norm_iteratedFDeriv_comp_norm_sq_rpow
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → ℝ) (θ2 : ℝ), 0 < θ2 → ∀ (κ : ℝ),
    (∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ (⊤ : ℕ∞) g s) → ∀ (W : Pos) (Cg : ℝ),
      0 ≤ Cg →
      (∀ j : ℕ, j ≤ m →
        |iteratedDeriv j g (‖W‖ ^ 2)| ≤
          Cg * (1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-((j : ℝ) + κ))) →
      ‖iteratedFDeriv ℝ m (fun W : Pos => g (‖W‖ ^ 2)) W‖ ≤
        C * Cg * ((1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2 + κ))) := by
  rcases m with _ | m
  · refine ⟨1, by norm_num, ?_⟩
    intro g θ2 hθ2pos κ hgcd W Cg hCg hbound
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 : |g (‖W‖ ^ 2)| ≤ Cg * (1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-κ) := by
      simpa [iteratedDeriv_zero] using hbound 0 (by omega)
    have hpow0 : (θ2 + ‖W‖ ^ 2) ^ (-κ) =
        (θ2 + ‖W‖ ^ 2) ^ (-(((0 : ℕ) : ℝ) / 2 + κ)) := by norm_num
    calc |g (‖W‖ ^ 2)|
        ≤ Cg * (1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-κ) := h0
      _ = 1 * Cg * ((1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-(((0 : ℕ) : ℝ) / 2 + κ))) := by
          rw [hpow0]; ring
  · -- m+1
    let M := m + 1
    let Cfin : ℝ := (Fintype.card (OrderedFinpartition M) : ℝ) * (2 : ℝ) ^ M
    have hCfin0 : 0 ≤ Cfin := by
      have : (0:ℝ) ≤ (Fintype.card (OrderedFinpartition M) : ℝ) := by positivity
      have h2 : (0:ℝ) ≤ (2:ℝ)^M := by positivity
      exact mul_nonneg this h2
    refine ⟨Cfin, hCfin0, ?_⟩
    intro g θ2 hθ2pos κ hgcd W Cg hCg hbound
    set s : ℝ := ‖W‖ ^ 2 with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hbasepos : 0 < θ2 + s := by
      have hWsq : (0 : ℝ) ≤ ‖W‖ ^ 2 := sq_nonneg ‖W‖
      simp only [s]
      linarith
    have h1s : 0 < 1 + s := by positivity
    have hcomp := iteratedFDeriv_comp (𝕜 := ℝ) (n := (M : WithTop ℕ∞))
      (g := g) (f := fun W : Pos => ‖W‖ ^ 2) (x := W)
      ((hgcd s hs0).of_le (by exact_mod_cast le_top))
      ((contDiff_norm_sq ℝ (n := (M : WithTop ℕ∞))).contDiffAt)
      (i := M) le_rfl
    set q := ftaylorSeries ℝ g s
    set p := ftaylorSeries ℝ (fun W : Pos => ‖W‖ ^ 2) W
    change ‖iteratedFDeriv ℝ M (g ∘ fun W : Pos => ‖W‖ ^ 2) W‖ ≤
      Cfin * Cg * ((1 + ‖W‖ ^ 2)⁻¹ * (θ2 + ‖W‖ ^ 2) ^ (-((M : ℝ) / 2 + κ)))
    rw [hcomp]
    rw [← hsdef]
    change ‖FormalMultilinearSeries.taylorComp q p M‖ ≤
      Cfin * Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)))
    rw [FormalMultilinearSeries.taylorComp]
    have hq_bound : ∀ j : ℕ, j ≤ M →
        ‖q j‖ ≤ Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((j : ℝ) + κ)) := by
      intro j hj
      change ‖iteratedFDeriv ℝ j g s‖ ≤ _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      simpa [hsdef] using hbound j hj
    have hinner : ∀ part : OrderedFinpartition M,
        (∏ i : Fin part.length, ‖p (part.partSize i)‖) ≤
          (2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) := by
      intro part
      have hfactor : ∀ i : Fin part.length,
          ‖p (part.partSize i)‖ ≤
            2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) := by
        intro i
        change ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ _
        have hkpos : 0 < part.partSize i := part.partSize_pos i
        have hb := norm_iteratedFDeriv_norm_sq_le (part.partSize i) W
        by_cases h1 : part.partSize i = 1
        · have hb' : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤
              2 * ‖W‖ := by simpa [h1] using hb
          have hWle : ‖W‖ ≤ (θ2 + s) ^ (1 / 2 : ℝ) := by
            have hWsq : ‖W‖ ^ 2 ≤ θ2 + s := by
              simp only [s]; linarith [sq_nonneg ‖W‖]
            have hsqrt := Real.sqrt_le_sqrt hWsq
            rw [Real.sqrt_sq (norm_nonneg W), Real.sqrt_eq_rpow] at hsqrt
            exact hsqrt
          calc _ ≤ 2 * ‖W‖ := hb'
            _ ≤ 2 * (θ2 + s) ^ (1 / 2 : ℝ) := by gcongr
            _ = 2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) := by
                rw [h1]; norm_num
        · by_cases h2 : part.partSize i = 2
          · have hb' : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ 2 := by
              simpa [h2] using hb
            have hrhs : 2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2) = 2 := by
              rw [h2]; norm_num
            rw [hrhs]; exact hb'
          · have hb' : ‖iteratedFDeriv ℝ (part.partSize i) (fun W : Pos => ‖W‖ ^ 2) W‖ ≤ 0 := by
              have hne0 : part.partSize i ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
              have hne1 : part.partSize i ≠ 1 := h1
              have hne2 : part.partSize i ≠ 2 := h2
              simpa [hne0, hne1, hne2] using hb
            exact le_trans hb' (by positivity)
      have hsum_e : (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2)) =
          (part.length : ℝ) - (M : ℝ) / 2 := by
        calc (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2))
            = ∑ i : Fin part.length, ((1 : ℝ) - (part.partSize i : ℝ) / 2) := by
              refine Finset.sum_congr rfl ?_; intro i _; ring
          _ = (∑ _i : Fin part.length, (1 : ℝ)) -
                ∑ i : Fin part.length, (part.partSize i : ℝ) / 2 := by
              rw [Finset.sum_sub_distrib]
          _ = (part.length : ℝ) -
                (∑ i : Fin part.length, (part.partSize i : ℝ)) / 2 := by
              rw [Finset.sum_div]; simp
          _ = (part.length : ℝ) - (M : ℝ) / 2 := by
              have hsum := orderedFinpartition_sum_partSize part
              have hcast : ∑ i : Fin part.length, ((part.partSize i : ℕ) : ℝ) = (M : ℝ) := by
                exact_mod_cast hsum
              rw [hcast]
      calc (∏ i : Fin part.length, ‖p (part.partSize i)‖)
          ≤ ∏ i : Fin part.length, (2 * (θ2 + s) ^ ((2 - (part.partSize i : ℝ)) / 2)) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_
            intro i _; exact hfactor i
        _ = (2 : ℝ) ^ part.length *
              (θ2 + s) ^ (∑ i : Fin part.length, ((2 - (part.partSize i : ℝ)) / 2)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            exact (Real.rpow_sum_of_pos hbasepos
              (fun i : Fin part.length => (2 - (part.partSize i : ℝ)) / 2) Finset.univ).symm
        _ = (2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) := by
            rw [hsum_e]
    have hterm : ∀ part : OrderedFinpartition M,
        ‖q.compAlongOrderedFinpartition p part‖ ≤
          ((2 : ℝ) ^ M * Cg) *
            ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by
      intro part
      have hnorm := part.norm_compAlongOrderedFinpartition_le
        (q part.length) (fun i => p (part.partSize i))
      have hjle : part.length ≤ M := part.length_le
      have hq := hq_bound part.length hjle
      have hp := hinner part
      have hq_nonneg : 0 ≤ Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) := by
        have h1 : 0 ≤ (1 + s)⁻¹ := by positivity
        have h2 : 0 ≤ (θ2 + s) ^ (-((part.length : ℝ) + κ)) := Real.rpow_nonneg hbasepos.le _
        exact mul_nonneg (mul_nonneg hCg h1) h2
      have hprod : ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖ ≤
          (Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ))) *
            ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) :=
        mul_le_mul hq hp (Finset.prod_nonneg fun i _ => norm_nonneg _) hq_nonneg
      have h2pow_le : (2 : ℝ) ^ part.length ≤ (2 : ℝ) ^ M :=

        pow_le_pow_right₀ (by norm_num) hjle
      have hpowcombine : (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) *
            (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2) =
          (1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)) := by
        rw [mul_assoc, ← Real.rpow_add hbasepos]
        congr 2
        ring
      have hfinal : ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖ ≤
          ((2 : ℝ) ^ M * Cg) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by
        calc ‖q part.length‖ * ∏ i : Fin part.length, ‖p (part.partSize i)‖
            ≤ (Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ))) *
                ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) := hprod
          _ = (Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)))) * (2 : ℝ) ^ part.length := by
              rw [show Cg * (1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) *
                    ((2 : ℝ) ^ part.length * (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) =
                    Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((part.length : ℝ) + κ)) *
                      (θ2 + s) ^ ((part.length : ℝ) - (M : ℝ) / 2)) * (2 : ℝ) ^ part.length by ring]
              rw [hpowcombine]
          _ ≤ (Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ)))) * (2 : ℝ) ^ M := by
              refine mul_le_mul_of_nonneg_left h2pow_le ?_
              exact mul_nonneg hCg (mul_nonneg (by positivity) (Real.rpow_nonneg hbasepos.le _))
          _ = ((2 : ℝ) ^ M * Cg) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by ring
      calc ‖q.compAlongOrderedFinpartition p part‖
          ≤ ‖q part.length‖ * (∏ i : Fin part.length, ‖p (part.partSize i)‖) := hnorm
        _ ≤ _ := hfinal
    calc ‖∑ part : OrderedFinpartition M, q.compAlongOrderedFinpartition p part‖
        ≤ ∑ part : OrderedFinpartition M, ‖q.compAlongOrderedFinpartition p part‖ := norm_sum_le _ _
      _ ≤ ∑ part : OrderedFinpartition M, ((2 : ℝ) ^ M * Cg) *
            ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) :=
          Finset.sum_le_sum (fun part _ => hterm part)
      _ = Cfin * Cg * ((1 + s)⁻¹ * (θ2 + s) ^ (-((M : ℝ) / 2 + κ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Cfin]
          ring

#print axioms sge_norm_iteratedFDeriv_comp_norm_sq_rpow

end RieszChaos.ProofsB
