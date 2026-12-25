module
public import RieszChaos.ProofsB.Mid.MidTripleLIntegral
public import RieszChaos.ProofsB.Mid.MidN8ShiftedRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- N⁻² times the distinct D'A triple sum. The only factor from
label counting is N, exactly as in eq:mid3. -/
theorem mid_N8_DA_assembly {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {N : ℕ} (hN : 0<N)
    (g : Fin N→Fin N→Fin N→Ω→(Pos→L[ℝ]ℝ))
    (A1 A2 : Fin N→Fin N→Ω→(Pos→L[ℝ]Pos))
    (Δ : Fin N→Ω→Pos)
    (hgm : ∀ i j k,Measurable (g i j k))
    (hA1 : ∀ i k,Measurable (A1 i k)) (hA2 : ∀ i k,Measurable (A2 i k))
    (hΔ : ∀ i,Measurable (Δ i))
    (R1 R2 : ℝ≥0∞)
    (h1 : ∀ i j k,i≠j→i≠k→j≠k→
      ∫⁻ Z,ENNReal.ofReal ‖g i j k Z‖*ENNReal.ofReal ‖A1 i k Z‖*ENNReal.ofReal ‖Δ i Z‖ ∂ρ≤R1)
    (h2 : ∀ i j k,i≠j→i≠k→j≠k→
      ∫⁻ Z,ENNReal.ofReal ‖g i j k Z‖*ENNReal.ofReal ‖A2 i k Z‖*ENNReal.ofReal ‖Δ k Z‖ ∂ρ≤R2) :
    (∫⁻ Z,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g i j k Z (A1 i k Z (Δ i Z)+A2 i k Z (Δ k Z)))| ∂ρ)≤(N:ℝ≥0∞)*(R1+R2) := by
  let H (i j k : Fin N) (Z : Ω) := g i j k Z (A1 i k Z (Δ i Z)+A2 i k Z (Δ k Z))
  have happ (i k : Fin N) : Measurable (fun Z=>A1 i k Z (Δ i Z)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hA1 i k).prodMk (hΔ i))
  have happ2 (i k : Fin N) : Measurable (fun Z=>A2 i k Z (Δ k Z)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hA2 i k).prodMk (hΔ k))
  have hHm (i j k : Fin N) : Measurable (H i j k) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hgm i j k).prodMk ((happ i k).add (happ2 i k)))
  have hterm (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) : ∫⁻ Z,ENNReal.ofReal |H i j k Z| ∂ρ≤R1+R2 := by
    have hp (Z : Ω) : ENNReal.ofReal |H i j k Z|≤
      ENNReal.ofReal ‖g i j k Z‖*ENNReal.ofReal ‖A1 i k Z‖*ENNReal.ofReal ‖Δ i Z‖+
      ENNReal.ofReal ‖g i j k Z‖*ENNReal.ofReal ‖A2 i k Z‖*ENNReal.ofReal ‖Δ k Z‖ := by
      have hr : |H i j k Z|≤‖g i j k Z‖*‖A1 i k Z‖*‖Δ i Z‖+
          ‖g i j k Z‖*‖A2 i k Z‖*‖Δ k Z‖ := by
        rw [←Real.norm_eq_abs]
        refine ((g i j k Z).le_opNorm _).trans ?_
        have hA := (norm_add_le (A1 i k Z (Δ i Z)) (A2 i k Z (Δ k Z))).trans (add_le_add ((A1 i k Z).le_opNorm (Δ i Z)) ((A2 i k Z).le_opNorm (Δ k Z)))
        exact (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (by ring)
      refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _)]
    refine (lintegral_mono hp).trans ?_
    have hm : Measurable (fun Z=>ENNReal.ofReal ‖g i j k Z‖*ENNReal.ofReal ‖A1 i k Z‖*ENNReal.ofReal ‖Δ i Z‖) := ((hgm i j k).norm.ennreal_ofReal.mul (hA1 i k).norm.ennreal_ofReal).mul (hΔ i).norm.ennreal_ofReal
    rw [lintegral_add_left hm]
    exact add_le_add (h1 i j k hij hik hjk) (h2 i j k hij hik hjk)
  have Hsum := mid_triple_lintegral H hHm (R1+R2) hterm
  have hsum : Measurable (fun Z=>midTripleSum (fun i j k=>H i j k Z)) := by
    unfold midTripleSum
    exact Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by
      split_ifs
      · exact hHm i j k
      · exact measurable_const)))
  change (∫⁻ Z,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>H i j k Z)| ∂ρ)≤_
  simp_rw [abs_mul,abs_of_nonneg (by positivity : 0≤((N:ℝ)^2)⁻¹),ENNReal.ofReal_mul (by positivity : 0≤((N:ℝ)^2)⁻¹)]
  rw [lintegral_const_mul _ hsum.abs.ennreal_ofReal]
  refine (mul_le_mul_of_nonneg_left Hsum bot_le).trans_eq ?_
  have hn : 0<((N:ℝ)^2) := by positivity
  rw [ENNReal.ofReal_inv_of_pos hn,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  have he : ((N:ℝ≥0∞)^2)⁻¹*(N:ℝ≥0∞)^3=(N:ℝ≥0∞) := by
    rw [show (N:ℝ≥0∞)^3=(N:ℝ≥0∞)^2*(N:ℝ≥0∞) by ring,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]
  rw [←mul_assoc,he]
end RieszChaos.ProofsB
