module

public import RieszChaos.ProofsB.Cut.RepSymPath
public import RieszChaos.ProofsB.Cut.RepSymTrunc
public import RieszChaos.ProofsB.Cut.RepSymMark
public import RieszChaos.ProofsB.Cut.CutMicroRows
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- An integrated polynomial symbol has a polynomial envelope in the two
initial marks even outside the good event. -/
theorem cut_repeat_sym_envelope (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (ha : ∀ N, UniformPolynomialSymbolBounds D.T (D.a N))
    (ha0 : ∃ a, ∀ N, D.a N = a) :
    ∃ k : ℕ, ∃ A e : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      let P := fun Z => ∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|
      Measurable P ∧ ∀ Z, |P Z| ≤ A * (N : ℝ) ^ e *
        (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k) := by
  obtain ⟨a, haeq⟩ := ha0
  have hag : UniformPolynomialSymbolBounds D.T a := haeq 0 ▸ ha 0
  obtain ⟨k,L,hL,hval⟩ := hag.bound 0
  obtain ⟨B,hB,hpath⟩ := cut_repeat_sym_global_phase D.hα hf D.hχ D.hrow
  let e := ((D.row.b : ℝ) * D.α) * (k : ℝ) + (D.row.a : ℝ) * D.α
  refine ⟨k, 2 * L * B ^ k, e, by positivity, ?_⟩
  intro N hN s hs n hn i j hij P
  let h := signH D.row N
  let a₁ := fun t => a (flowClamp D.T t)
  have hmeas := cut_repeat_sym_clamped_meas D.hT hag.continuous
  have hraw : ∀ u Z, cut_raw D n N s i j u Z =
      cutPredictedSymbol a₁ D.χ D.row D.flow n s i j u Z := by
    intro u Z
    simp only [cut_raw, haeq N, a₁]
  have hh := signH_pos D.row hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hm : Measurable (fun p : Config N × ℝ => |cut_raw D n N s i j p.2 p.1|) := by
    have hmap : Measurable (fun p : Config N × ℝ => ((s,p.1),p.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    simpa only [hraw, Real.norm_eq_abs, Function.comp_apply] using
      ((cut_meas_predictedSymbol hmeas D.hχ D.row D.flow n hN i j).comp hmap).norm
  refine ⟨?_, ?_⟩
  · have heq : P = fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s i j u Z| := by
      funext Z
      exact intervalIntegral.integral_of_le hh.le
    rw [heq]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).measurable
  · intro Z
    let S := japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k
    let Q := L * (B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α)) ^ k * S
    have hS : 0 ≤ S := add_nonneg (pow_nonneg (japaneseBracket_pos _).le _) (pow_nonneg (japaneseBracket_pos _).le _)
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hu (u : ℝ) (hu : u ∈ Ioc 0 h) :
        |cut_raw D n N s i j u Z| ≤ 2 * Q * signA D.row N ^ (-D.α) := by
      rw [hraw]
      apply cut_repeat_sym_amplitude D.hα D.row D.hrow D.hχ D.flow n s hN i j u hQ Z
      intro z hz
      have htime : s + u ∈ profileTimeInterval D.T :=
        ⟨add_nonneg hs.1 hu.1.le, by linarith [hs.2, hu.2, signH_le_one D.hrow hN]⟩
      have hvalu := hval (s + u) htime z
      rw [norm_iteratedFDeriv_zero] at hvalu
      dsimp [a₁]
      rw [flowClamp_eq_of_mem htime]
      have aux (k' : Fin N) (hk : k' = i ∨ k' = j)
          (hz' : z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j k' u Z) :
          japaneseBracket z ≤ B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α) * japaneseBracket (Z k') := by
        rw [hz']
        exact hpath N hN s hs n hn i j k' Z hij hk u (Ioc_subset_Icc_self hu)
      have hpow (k' : Fin N) (hk : k' = i ∨ k' = j) : japaneseBracket (Z k') ^ k ≤ S := by
        rcases hk with hki | hkj
        · subst k'
          exact le_add_of_nonneg_right (pow_nonneg (japaneseBracket_pos _).le _)
        · subst k'
          exact le_add_of_nonneg_left (pow_nonneg (japaneseBracket_pos _).le _)
      have hz' : z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z ∨
          z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z := by simpa using hz
      obtain ⟨k', hk, hz'⟩ : ∃ k', (k' = i ∨ k' = j) ∧
          z = predictedPath D.α D.χ D.row D.flow.Φ n s N i j k' u Z := by
        rcases hz' with he | he
        · exact ⟨i, Or.inl rfl, he⟩
        · exact ⟨j, Or.inr rfl, he⟩
      refine hvalu.trans ?_
      calc
        _ ≤ L * ((B * (N : ℝ) ^ ((D.row.b : ℝ) * D.α) * japaneseBracket (Z k')) ^ k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (japaneseBracket_pos z).le (aux k' hk hz') _) hL
        _ ≤ Q := by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow k' hk) (by positivity)
    have hPnn : 0 ≤ P Z := intervalIntegral.integral_nonneg hh.le (fun _ _ => abs_nonneg _)
    rw [abs_of_nonneg hPnn, show P Z = ∫ u in Ioc 0 h, |cut_raw D n N s i j u Z| from
      intervalIntegral.integral_of_le hh.le]
    calc
      _ ≤ ∫ _u in Ioc 0 h, 2 * Q * signA D.row N ^ (-D.α) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) integrableOn_const
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hu))
      _ = h * (2 * Q * signA D.row N ^ (-D.α)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le]
      _ ≤ 2 * Q * signA D.row N ^ (-D.α) :=
        mul_le_of_le_one_left (mul_nonneg (by positivity) (Real.rpow_nonneg (signA_pos D.row hN).le _)) (signH_le_one D.hrow hN)
      _ = _ := by
        have hA : signA D.row N ^ (-D.α) = (N : ℝ) ^ ((D.row.a : ℝ) * D.α) := by
          dsimp [signA, lengthScale]
          rw [← Real.rpow_mul hNp.le, show -(D.row.a : ℝ) * -D.α = (D.row.a : ℝ) * D.α by ring]
        dsimp only [Q, e, S]
        rw [hA, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((D.row.b : ℝ) * D.α)) k,
          ← Real.rpow_mul hNp.le, Real.rpow_add hNp]
        ring

/-- Uniform fourth moment needed on the complement of the good cutoff. -/
theorem cut_repeat_sym_fourth (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g)
    (ha : ∀ N, UniformPolynomialSymbolBounds D.T (D.a N))
    (ha0 : ∃ a, ∀ N, D.a N = a) :
    ∃ A e : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      let P := fun Z => ∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|
      let μ := productLaw (D.F N) s N
      Integrable (fun Z => P Z ^ 2) μ ∧ MemLp (fun Z => P Z ^ 2) (ENNReal.ofReal 2) μ ∧
      (∫ Z, P Z ^ 4 ∂μ) ≤ A * (N : ℝ) ^ e := by
  obtain ⟨k, A, e, hA, henv⟩ := cut_repeat_sym_envelope D hf ha ha0
  obtain ⟨C, hC, hC'⟩ := cut_repeat_sym_mark_moment hf (4 * k)
  refine ⟨16 * A ^ 4 * C, 4 * e, by positivity, ?_⟩
  intro N hN s hs n hn i j hij P μ
  have hs' := profileTimeInterval_subset hs
  let _ := hf.isProbabilityMeasure_vlasovMeasure D.frame hs'
  have hμ : μ = productLaw D.g s N := by simp [μ, hF N]
  let _ : IsFiniteMeasure μ := by rw [hμ, productLaw_eq_pi]; infer_instance
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let U := A * (N : ℝ) ^ e
  have hU : 0 ≤ U := by positivity
  let g := fun l (Z : Config N) => japaneseBracket (Z l) ^ (4 * k)
  obtain ⟨hm, hbound⟩ := henv N hN s hs n hn i j hij
  have hi (l : Fin N) : Integrable (g l) μ := by
    rw [hμ]
    exact cut_repeat_sym_integrable_eval hf hs' N l _
  have hi' (l : Fin N) : (∫ Z, g l Z ∂μ) ≤ C := by
    rw [hμ]
    rw [show (fun Z => g l Z) = fun Z => japaneseBracket (Z l) ^ (4 * k) from rfl,
      cut_repeat_sym_moment_eval (T := D.T)]
    exact hC' s hs'
  have hpoint (Z : Config N) : P Z ^ 4 ≤ (8 * U ^ 4) * (g i Z + g j Z) := by
    rw [← pow_abs_two_mul (n := 2) (P Z)]
    have hni : 0 ≤ japaneseBracket (Z i) ^ k := pow_nonneg (japaneseBracket_pos _).le _
    have hnj : 0 ≤ japaneseBracket (Z j) ^ k := pow_nonneg (japaneseBracket_pos _).le _
    calc
      _ ≤ (U * (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbound Z) 4
      _ ≤ U ^ 4 * ((2 : ℝ) ^ (4 - 1 : ℕ) * ((japaneseBracket (Z i) ^ k) ^ 4 +
          (japaneseBracket (Z j) ^ k) ^ 4)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (add_pow_le hni hnj 4) (by positivity)
      _ = _ := by simp only [g, pow_mul, Nat.mul_comm 4 k]; ring
  have hdom := ((hi i).add (hi j)).const_mul (8 * U ^ 4)
  have h4 : Integrable (fun Z => P Z ^ 4) μ :=
    hdom.mono' (hm.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun Z => by rw [Real.norm_of_nonneg (by positivity)]; exact hpoint Z)
  have h2lp : MemLp (fun Z => P Z ^ 2) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h4
  refine ⟨h2lp.integrable (by norm_num), h2lp, ?_⟩
  calc
    _ ≤ ∫ Z, (8 * U ^ 4) * (g i Z + g j Z) ∂μ :=
      integral_mono h4 hdom hpoint
    _ = (8 * U ^ 4) * ((∫ Z, g i Z ∂μ) + ∫ Z, g j Z ∂μ) := by
      rw [integral_const_mul, integral_add (hi i) (hi j)]
    _ ≤ (8 * U ^ 4) * (C + C) :=
      mul_le_mul_of_nonneg_left (add_le_add (hi' i) (hi' j)) (by positivity)
    _ = _ := by
      dsimp [U]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ)^e) 4, ← Real.rpow_mul hN₀.le,
        show e * ((4 : ℕ) : ℝ) = 4 * e by norm_num [mul_comm]]
      ring

end RieszChaos.ProofsB
