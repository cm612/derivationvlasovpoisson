module

public import ChaosF.Section7.Proofs.SignedSuffixEncounter
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Positive selection imposes the individual inverse-cubic row bounds
for both endpoints, not merely a bound on their sum. -/
theorem signed_incr_mult_row {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (hP : F.P.Ok) (hN : 0<N) (i j k : Fin N)
    (hk : k ∈ (Finset.univ.erase i).erase j) (hm : 0 < F.mult s Z i j) :
    F.Lrow s Z i k < 2/gz 2 N ∧ F.Lrow s Z j k < 2/gz 2 N := by
  have hgz := guard_gz_pos N hN 2
  constructor
  · apply (lt_div_iff₀ hgz).2
    rw [mul_comm]
    by_contra! h
    have hz := hP.χ.outer _ h
    have hprod : F.mult s Z i j=0 := by
      unfold Pred.mult
      exact Finset.prod_eq_zero hk (by rw [hz,zero_mul])
    exact hm.ne' hprod
  · apply (lt_div_iff₀ hgz).2
    rw [mul_comm]
    by_contra! h
    have hz := hP.χ.outer _ h
    have hprod : F.mult s Z i j=0 := by
      unfold Pred.mult
      exact Finset.prod_eq_zero hk (by rw [hz,mul_zero])
    exact hm.ne' hprod

/-- The inverse cube with (R+|x|) is below the first positive part
of the multiplier integrand. -/
theorem signed_incr_cube_below_row (R r : ℝ) (hR : 0<R) (hr : 0≤r) :
    ((R+r)^3)⁻¹ ≤ ((R^2+r^2)^(3/2:ℝ))⁻¹ := by
  apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hh : R^2+r^2 ≤ (R+r)^2 := by nlinarith [mul_nonneg hR.le hr]
  calc
    _ ≤ ((R+r)^2)^(3/2:ℝ) := Real.rpow_le_rpow (by positivity) hh (by norm_num)
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
      norm_num

/-- A full coarse row controls the retained suffix row before taking
its cap; if the full row is at most one then the cap is inactive. -/
theorem signed_incr_suffix_uncap {F : Pred} {N : ℕ} (L : Restart N) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hR : 0 < scRf N) (i k : Fin N)
    (hB : F.Bw L.I.a Zh (Icc F.α F.θ) i k ≤ 1) :
    Hw F L Zh i k = F.Bw L.I.a Zh (Icc L.I.b L.T') i k := by
  have hsubset := signed_suffix_subset hL
  have hi := guard_B_int L.I.a Zh P Bs T pad Cf cf h i k hR
  have hle : F.Bw L.I.a Zh (Icc L.I.b L.T') i k ≤ F.Bw L.I.a Zh (Icc F.α F.θ) i k := by
    unfold Pred.Bw
    apply mul_le_mul_of_nonneg_left _ (by unfold charge scTau powScale; positivity)
    exact setIntegral_mono_set hi (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ ht => hsubset ht)
  exact min_eq_right (hle.trans hB)

end ChaosF.S7
