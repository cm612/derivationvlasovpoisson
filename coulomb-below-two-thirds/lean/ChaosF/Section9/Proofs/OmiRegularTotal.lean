module

public import ChaosF.Section9.Proofs.OmiRegularTelescope
public import ChaosF.Section9.Proofs.OmiRegularMixedPrim
public import ChaosF.Section9.Proofs.OmiRegularSplit
public import ChaosF.Section9.Proofs.OmiMixed

/-! # Mixed and displaced impulse budgets over the full inner partition -/

@[expose] public section
namespace ChaosF.Proofs
open S3 S9 Set MeasureTheory Classical

variable {N : ℕ}

noncomputable def omi_regular_mixed (E : Env) (Z : ℝ → Config N) (U : Finset (Fin N)) (a b : ℝ) :=
  ∫ u in a..b, ∑ i ∈ U, ∑ j ∈ Finset.univ.filter
    (fun j => j ∉ U ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ dm N),
      charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖

noncomputable def omi_regular_work (E : Env) (Z : ℝ → Config N) (te : ℝ) (R : Run N)
    (l : ℕ) (a b : ℝ) :=
  let D := R.block E Z te l
  let H := R.H l
  omi_regular_mixed E Z (R.U E Z te l) a b +
    (H.displacedImpulse D (b-D.t₀) - H.displacedImpulse D (a-D.t₀))

theorem omi_regular_work_eq (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (te : ℝ) (R : Run N) (l : ℕ) (a b : ℝ) :
    let D := R.block E Z te l
    let P := fun t => omi_regular_mixed E Z (R.U E Z te l) 0 t +
      (R.H l).displacedImpulse D (t-D.t₀)
    omi_regular_work E Z te R l a b = P b - P a := by
  dsimp only [omi_regular_work, omi_regular_mixed]
  rw [omi_regular_mixed_prim hN E hζ Z hZ _ a b]
  ring

theorem omi_regular_work_sum (T : ℝ) (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ E : Env, E.T = T → Cutoff E.ζ →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ te : ℝ, 0 ≤ te → ∀ R : Run N,
      ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
        omi_regular_work E Z te R (j / (nOuter T N * nInner T N)) I.a I.b) =
      ∑ l ∈ Finset.range (nSteps (blockLen T N) te),
        omi_regular_work E Z te R l (startOf (blockLen T N) l) (endOf (blockLen T N) te l) := by
  obtain ⟨N₁,h₁⟩ := partition_lengths_proof T hT
  obtain ⟨N₂,h₂⟩ := omi_regular_grid T hT
  refine ⟨max N₁ N₂,?_⟩
  intro N hn hN E hET hζ Z hZ te ht R
  subst T
  obtain ⟨_,_,_,hB,_,hI,_⟩ := h₁ N ((le_max_left _ _).trans hn)
  have hH : 0 < blockLen E.T N := (half_pos (show 0 < scBigH N from powScale_pos _ (by omega))).trans_le hB.1
  have hh : 0 < innerLen E.T N := (half_pos (show 0 < scH N from powScale_pos _ (by omega))).trans_le hI.1
  let L := fun j : ℕ => j / (nOuter E.T N * nInner E.T N)
  let P := fun l t => omi_regular_mixed E Z (R.U E Z te l) 0 t +
    (R.H l).displacedImpulse (R.block E Z te l) (t-(R.block E Z te l).t₀)
  have hL (j : ℕ) (hj : j < nSteps (innerLen E.T N) te) :
      L j < nSteps (blockLen E.T N) te ∧ startOf (blockLen E.T N) (L j) ≤ startOf (innerLen E.T N) j ∧
      startOf (innerLen E.T N) j ≤ endOf (innerLen E.T N) te j ∧
      endOf (innerLen E.T N) te j ≤ endOf (blockLen E.T N) te (L j) := by
    obtain ⟨hl,_,ha,hab,hb,_⟩ := h₂ N ((le_max_right _ _).trans hn) hN E rfl R Z te j hj
    change endOf (innerLen E.T N) te j ≤ startOf (blockLen E.T N) (L j) +
      (endOf (blockLen E.T N) te (L j) - startOf (blockLen E.T N) (L j)) at hb
    exact ⟨hl,ha,hab,by linarith only [hb]⟩
  simp only [omi_regular_work_eq hN E hζ Z hZ te R]
  exact omi_regular_telescope hH hh ht L P hL

theorem omi_regular_work_block (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ te ∈ Icc 0 T,
      ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ l < nSteps (blockLen T N) te,
        omi_regular_work E Z te R l (startOf (blockLen T N) l) (endOf (blockLen T N) te l) ≤
          2 * (N:ℝ)^(-c) * (likelihoodScale N * scBigH N) := by
  obtain ⟨c,hc,Nu,hu⟩ := omi_mixed_pairs T pad Cf cf r hr
  obtain ⟨d,hd,Nv,hv⟩ := omi_mixed_budget r hr
  refine ⟨min c d,lt_min hc hd,max Nu Nv,?_⟩
  intro E hE hT N hn hN Z hZ te ht R hR l hl
  subst T
  let D := R.block E Z te l
  let H := R.H l
  obtain ⟨hReady,_,_,hY,hreg⟩ := hR l hl
  have h0 := hReady.physical.range.1
  have hy : 0 ≤ H.Y D D.tf := intervalIntegral.integral_nonneg h0 fun u _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j
  have hnr : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hk : 0 ≤ R.k := (Real.rpow_nonneg hnr.le _).trans hReady.k_low
  have hpay := hv N ((le_max_right _ _).trans hn) hN E.β hE.beta R.k (H.Y D D.tf) hk hReady.k_up hY
  have hdisp := hreg.displaced D.tf ⟨h0,le_rfl⟩
  have hL : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hC := hr.2.2.1
  have hpos : 0 ≤ R.k * (r.C * logScale N ^ r.m * (charge N / coreRadius E.β N) *
      (1 / sc eUm N + scBigH N / sc ehs N)) := by
    unfold charge coreRadius sc scBigH powScale
    positivity
  have hv' : H.displacedImpulse D D.tf ≤ (N:ℝ)^(-d) * (likelihoodScale N * scBigH N) := by
    exact hdisp.trans ((show r.C * H.Y D D.tf ≤ _ from
      le_trans (by linarith only [hy] : r.C * H.Y D D.tf ≤ (1+r.C) * H.Y D D.tf)
        (le_add_of_nonneg_right hpos)).trans hpay)

  have hu' := hu E hE rfl N ((le_max_left _ _).trans hn) hN Z hZ te ht R hR l hl
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 ≤ likelihoodScale N * scBigH N := by unfold likelihoodScale scBigH powScale; positivity
  have h₀ : H.displacedImpulse D 0 = 0 := by simp [Entries.displacedImpulse]
  change omi_regular_mixed E Z (R.U E Z te l) _ _ +
    (H.displacedImpulse D D.tf - H.displacedImpulse D (D.t₀-D.t₀)) ≤ _
  rw [sub_self,h₀,sub_zero,two_mul,add_mul]
  exact add_le_add
    (hu'.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1
      (neg_le_neg (min_le_left _ _))) hp))
    (hv'.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1
      (neg_le_neg (min_le_right _ _))) hp))

end ChaosF.Proofs
