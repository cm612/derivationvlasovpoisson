module

public import RieszChaos.ProofsB.Cut.AsmRefTailInt
public import RieszChaos.ProofsB.Cut.AsmRefEnvelope
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.AsmVisitRates
public import RieszChaos.ProofsB.S11Scale

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped BigOperators

theorem cut_asm_ref_gain_lower (r : ScalesRow) (hr : IsSignScaleRow r) {N : ℕ}
    (hN : 1 ≤ N) : (N:ℝ)^(-(1:ℝ)) ≤ cut_asm_gain_scale r N := by
  have hN₀ : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold cut_asm_gain_scale S11.transcostHscale
  split_ifs
  · unfold signH lengthScale
    rw [← Real.rpow_mul hN₀]
    apply Real.rpow_le_rpow_of_exponent_le hN₁
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  · exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)

set_option maxHeartbeats 650000 in
/-- With threshold `N ^ δ`, the normalized exact weighted tail has even
an arbitrary polynomial saving. -/
theorem cut_asm_ref_tail (D : CutTrial) (hEnv : cut_asm_ref_raw_envelope D) (n : ℕ) (hn : 0 < n) (δ P : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let R := (N:ℝ)^δ
      let m := signm D.row N
      let h := signH D.row N
      let l := 20*m
      let μ := productLaw (D.F N) s N
      let Q := cut_asm_ref_tail_weight D n N s R
      (∀ i j : Fin N, i < j →
        Integrable (Function.uncurry (Q i j)) ((volume.restrict (Ioc l h)).prod μ)) ∧
      ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, ∫ Z, Q i j u Z ∂μ) ≤ L*(N:ℝ)^(-P) := by
  obtain ⟨k,A,e,hA,HE⟩ := hEnv
  obtain ⟨C,hC,H⟩ := cut_asm_ref_tail_integral D (cut_path_trial D)
  obtain ⟨p,hp⟩ := exists_nat_gt ((e+4+P)/δ)
  obtain ⟨M,hM,HM⟩ := H k p
  let L := 12*C*M*A*(2:ℝ)^p
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  filter_upwards [HE,eventually_ge_atTop (2:ℕ),S11.eventually_forty_m_le_h D.row D.hrow]
    with N HE hN Hmh
  intro s hs R m h l μ Q
  have h1 : 1 ≤ N := by omega
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hm : 0 < m := signm_pos D.row h1
  have hlh : l ≤ h := by dsimp [l,m,h]; linarith only [hm,Hmh]
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  let B := 12*C*M*(A*(N:ℝ)^e)*(N:ℝ)^2/(R/2)^p
  have hB : 0 ≤ B := by dsimp [B,R]; positivity
  have hpair (i j : Fin N) (hij : i<j) :=
    HM n N hN s hs' R (A*(N:ℝ)^e) (by dsimp [R]; positivity) (by positivity)
      i j hlh (fun u hu Z => HE s hs n hn i j hij.ne u
        ⟨(lt_of_le_of_lt (show 0 ≤ l by dsimp [l]; positivity) hu.1).le,hu.2⟩ Z)
  refine ⟨fun i j hij => (hpair i j hij).1,?_⟩
  have hNm : (1:ℝ) ≤ (N:ℝ)*m := by
    dsimp [m,signm,lengthScale]
    calc
      1 ≤ (N:ℝ)^(1+- (D.row.m:ℝ)) := by
        apply Real.one_le_rpow hN₁
        rcases D.hrow with hr | hr <;> rw [hr] <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
      _ = _ := by rw [Real.rpow_add hN₀,Real.rpow_one]
  have hq : 0 ≤ ((N:ℝ)*m)⁻¹ := by positivity
  have hsum : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in l..h, ∫ Z, Q i j u Z ∂μ) ≤ (N:ℝ)^2*B := by
    calc
      _ ≤ ∑ _i : Fin N, (N:ℝ)*B := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ _j ∈ Finset.univ.filter (i < ·), B :=
            Finset.sum_le_sum fun j hj => (hpair i j (Finset.mem_filter.mp hj).2).2
          _ = ((Finset.univ.filter (i < ·)).card:ℝ)*B := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
            have hc : (Finset.univ.filter (i < ·)).card ≤ N := by
              simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (i < ·))
            exact_mod_cast hc) hB
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  calc
    _ ≤ ((N:ℝ)*m)⁻¹*((N:ℝ)^2*B) := mul_le_mul_of_nonneg_left hsum hq
    _ ≤ (N:ℝ)^2*B := mul_le_of_le_one_left (by positivity) ((inv_le_one₀ (by positivity)).2 hNm)
    _ = L*(N:ℝ)^(e+4-δ*(p:ℝ)) := by
      have hden : (R/2)^p = (N:ℝ)^(δ*(p:ℝ))/(2:ℝ)^p := by
        unfold R
        rw [div_pow,← Real.rpow_natCast ((N:ℝ)^δ) p,← Real.rpow_mul hN₀.le]
      unfold B L
      rw [hden,div_div_eq_mul_div]
      have hpow : (N:ℝ)^e*(N:ℝ)^2*(N:ℝ)^2/(N:ℝ)^(δ*(p:ℝ)) =
          (N:ℝ)^(e+4-δ*(p:ℝ)) := by
        rw [← Real.rpow_two,← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_sub hN₀]
        congr 1
        ring
      rw [← hpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by
        have h := (div_lt_iff₀ hδ).1 hp
        linarith only [h])) (by dsimp [L]; positivity)

end RieszChaos.ProofsB
