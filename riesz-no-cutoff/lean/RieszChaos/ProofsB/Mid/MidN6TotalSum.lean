module
public import RieszChaos.ProofsB.Mid.MidTripleLIntegral
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- Exact grouped N6 scale assembly for arbitrary measurable summands. -/
theorem mid_N6_total_sum {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    {N : ℕ} (hN : 0<N) (LL : Fin N→Fin N→Fin N→Ω→ℝ)
    (RR : Fin N→Fin N→Fin N→Fin N→Ω→ℝ)
    (hLLm : ∀ i j m,Measurable (LL i j m))
    (hRRm : ∀ i j m k,Measurable (RR i j m k))
    {L R : ℝ} (hL : 0≤L) (hR : 0≤R)
    (hLin : ∀ i j m,i≠j→i≠m→j≠m→∫⁻ Z,ENNReal.ofReal |LL i j m Z| ∂ρ≤ENNReal.ofReal L)
    (hRem : ∀ i j m k,i≠j→i≠m→j≠m→k∉({i,j,m}:Finset (Fin N))→∫⁻ Z,ENNReal.ofReal |RR i j m k Z| ∂ρ≤ENNReal.ofReal R) :
    (∫⁻ Z,ENNReal.ofReal |((N:ℝ)^2)⁻¹*((N:ℝ)⁻¹*midTripleSum (fun i j m=>LL i j m Z)+
         midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},RR i j m k Z))| ∂ρ)≤ENNReal.ofReal (L+(N:ℝ)^2*R) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let RG (i j m : Fin N) (Z : Ω) := ∑ k∈Finset.univ \ {i,j,m},RR i j m k Z
  have hRGm (i j m : Fin N) : Measurable (RG i j m) := Finset.measurable_sum _ (fun k _=>hRRm i j m k)
  have HL := mid_triple_lintegral (μ:=ρ) LL hLLm (ENNReal.ofReal L) hLin
  have hRG (i j m : Fin N) (hij : i≠j) (him : i≠m) (hjm : j≠m) :
      (∫⁻ Z,ENNReal.ofReal |RG i j m Z| ∂ρ)≤(N:ℝ≥0∞)*ENNReal.ofReal R := by
    refine (mid_finite_lintegral (Finset.univ \ {i,j,m}) (RR i j m) (fun k _=>hRRm i j m k)).trans ?_
    have H : (∑ k∈Finset.univ \ {i,j,m},∫⁻ Z,ENNReal.ofReal |RR i j m k Z| ∂ρ)≤
        ∑ _k∈Finset.univ \ {i,j,m},ENNReal.ofReal R :=
      Finset.sum_le_sum (fun k hk=>hRem i j m k hij him hjm (Finset.mem_sdiff.mp hk).2)
    refine H.trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.univ \ ({i,j,m}:Finset (Fin N))).card≤N from (Finset.card_le_card (Finset.sdiff_subset)).trans (by simp))) bot_le
  have HR := mid_triple_lintegral (μ:=ρ) RG hRGm ((N:ℝ≥0∞)*ENNReal.ofReal R) hRG
  let Ltot (Z : Ω) := midTripleSum (fun i j m=>LL i j m Z)
  let Rtot (Z : Ω) := midTripleSum (fun i j m=>RG i j m Z)
  have hLtm : Measurable Ltot := by
    unfold Ltot midTripleSum
    exact Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun m _=>by split_ifs; exact hLLm i j m; exact measurable_const)))
  have hRtm : Measurable Rtot := by
    unfold Rtot midTripleSum
    exact Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun m _=>by split_ifs; exact hRGm i j m; exact measurable_const)))
  simp_rw [abs_mul,abs_of_nonneg (by positivity : 0≤((N:ℝ)^2)⁻¹),ENNReal.ofReal_mul (by positivity : 0≤((N:ℝ)^2)⁻¹)]
  have hm : Measurable (fun Z=>ENNReal.ofReal |(N:ℝ)⁻¹*Ltot Z+Rtot Z|) := ((hLtm.const_mul _).add hRtm).abs.ennreal_ofReal
  change (∫⁻ Z,ENNReal.ofReal (((N:ℝ)^2)⁻¹)*ENNReal.ofReal |(N:ℝ)⁻¹*Ltot Z+Rtot Z| ∂ρ)≤_
  rw [lintegral_const_mul _ hm]
  have H : (∫⁻ Z,ENNReal.ofReal |(N:ℝ)⁻¹*Ltot Z+Rtot Z| ∂ρ)≤
      ENNReal.ofReal (N:ℝ)⁻¹*((N:ℝ≥0∞)^3*ENNReal.ofReal L)+(N:ℝ≥0∞)^3*((N:ℝ≥0∞)*ENNReal.ofReal R) := by
    have H' := lintegral_mono (μ:=ρ) (fun Z=>ENNReal.ofReal_le_ofReal (abs_add_le ((N:ℝ)⁻¹*Ltot Z) (Rtot Z)))
    simp_rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),abs_mul,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹),ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)⁻¹)] at H'
    have hmL : Measurable (fun Z=>ENNReal.ofReal (N:ℝ)⁻¹*ENNReal.ofReal |Ltot Z|) := measurable_const.mul hLtm.abs.ennreal_ofReal
    rw [lintegral_add_left hmL,lintegral_const_mul _ hLtm.abs.ennreal_ofReal] at H'
    exact H'.trans (add_le_add (mul_le_mul_of_nonneg_left HL bot_le) HR)
  refine (mul_le_mul_of_nonneg_left H bot_le).trans_eq ?_
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow hn.le,
    ←ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)^3),←ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)⁻¹)]
  rw [←ENNReal.ofReal_mul hn.le,←ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)^3),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
end RieszChaos.ProofsB
