module

public import ChaosF.Section7.Proofs.TclClass
public import ChaosF.Section7.Proofs.StgBdyF
public import ChaosF.Section7.Proofs.TutAux

/-! # Point L: the boundary probe (Job STG, tripbrief part 3)

`stg_boundary`: pairs `(i,j)` whose reference paths meet within a radius `y ∈ [R_dir, R]` during the step, with relative
speed `∈ [u, 2u]`, and which are fine at scale `z` on the suffix `[b, T']`, form a family of size at most
`C N² y z min(y,z) u³ D` (`D` the degree bound), after removal of `C log^m N · p` labels.
Statement only: the proof is in StgBoundary*.lean (plan: tripbrief points J, K1, K2).
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- **Boundary probe** (point L): the pairs met within `y ∈ [R_dir, R]` at a fixed speed class are few. -/
theorem stg_boundary (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → (∃ Λl : ℝ, L.Ok F Λl) → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
          ∀ y ∈ Icc (scRdir N) (scRf N), ∀ u ∈ Icc (scBf N / 4) (4 * Real.log N ^ 2),
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ 𝒮 : Finset (Fin 2 → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O) ∧
              u ≤ spd F L back Z (τ 0) (τ 1) ∧ spd F L back Z (τ 0) (τ 1) ≤ 2 * u ∧
              L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y ∧
              Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1)) →
            (∃ (Λ' : ℝ) (S' : Finset (Fin N)), F.Coarse (L.I.from' back) Z 20 Λ' S' ∧ ∀ τ ∈ 𝒮, ∀ i, τ i ∈ S') →
            ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
              (𝒮.card : ℝ) ≤ C * (N : ℝ) ^ 2 * y * z * min y z * u ^ 3 * D := by
  obtain ⟨C1, hC1, m1, N1, hK1⟩ := stg_bdy_K1 P hP Bs T pad Cf cf κ (a + 1) hκ (by linarith)
  obtain ⟨C2, hC2, m2, N2, hK2⟩ := stg_bdy_K2 P hP Bs T pad Cf cf κ (a + 1) hκ (by linarith)
  refine ⟨C1 + C2, by linarith, max m1 m2, max (max N1 N2) 3, ?_⟩
  intro F N L back hN hS hLex ha1 hab hbT hTθ
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1', hN2'⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  obtain ⟨G1, hG1, hZ1⟩ := hK1 F N L back hN1' hS hLex ha1 hab hbT hTθ
  obtain ⟨G2, hG2, hZ2⟩ := hK2 F N L back hN2' hS hLex ha1 hab hbT hTθ
  obtain ⟨hlogL, hL1⟩ := tut_log_le_p N hN1
  have hL0 : 0 ≤ likelihoodScale N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  -- the confidence: two failure sets at level `a+2` give level `a`
  have hcompl : (productLaw F.E.f (L.I.from' back) N) (G1 ∩ G2)ᶜ ≤
      ENNReal.ofReal (1 * Real.exp (-a * likelihoodScale N)) := by
    rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add hG1.2 hG2.2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(a + 1 + 1) * likelihoodScale N) =
        Real.exp (-a * likelihoodScale N) * Real.exp (-(2 * likelihoodScale N)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hx : (2 : ℝ) ≤ Real.exp (2 * likelihoodScale N) := by
      linarith [Real.add_one_le_exp (2 * likelihoodScale N)]
    have key : 2 * Real.exp (-(2 * likelihoodScale N)) ≤ 1 := by
      have hp := Real.exp_pos (2 * likelihoodScale N)
      rw [Real.exp_neg, mul_inv_le_iff₀ hp]
      linarith
    have E0 : 0 ≤ Real.exp (-a * likelihoodScale N) := (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left key E0
    rw [one_mul, one_mul, e1]
    nlinarith
  refine ⟨G1 ∩ G2, ⟨hG1.1.inter hG2.1, hcompl⟩, ?_⟩
  intro Z hZ
  obtain ⟨O1, hO1, hc1⟩ := hZ1 Z hZ.1
  obtain ⟨O2, hO2, hc2⟩ := hZ2 Z hZ.2
  refine ⟨O1 ∪ O2, ?_, ?_⟩
  · have hcard : ((O1 ∪ O2).card : ℝ) ≤ (O1.card : ℝ) + (O2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hp1 : C1 * (Real.log N) ^ m1 * likelihoodScale N ≤
        C1 * (Real.log N) ^ (max m1 m2) * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hlog1 (le_max_left _ _)) hC1.le) hL0
    have hp2 : C2 * (Real.log N) ^ m2 * likelihoodScale N ≤
        C2 * (Real.log N) ^ (max m1 m2) * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hlog1 (le_max_right _ _)) hC2.le) hL0
    have e : (C1 + C2) * (Real.log N) ^ (max m1 m2) * likelihoodScale N =
        C1 * (Real.log N) ^ (max m1 m2) * likelihoodScale N +
          C2 * (Real.log N) ^ (max m1 m2) * likelihoodScale N := by ring
    linarith
  · intro y hy u hu z hz 𝒮 h𝒮 _ D hD
    have hyp : 0 < y := lt_of_lt_of_le (stg_rdir_pos N hN1) hy.1
    have hzp : 0 < z := lt_of_lt_of_le (stg_eps_pos F N hN1) hz.1
    have hup : 0 < u := lt_of_lt_of_le (div_pos (stg_bf_pos N hN1) (by norm_num)) hu.1
    rcases le_or_gt z y with hzy | hyz
    · have h' : ∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O1) ∧
          u ≤ spd F L back Z (τ 0) (τ 1) ∧ spd F L back Z (τ 0) (τ 1) ≤ 2 * u ∧
          L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y ∧
          Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) := fun τ hτ =>
        ⟨(h𝒮 τ hτ).1, fun i hi => (h𝒮 τ hτ).2.1 i (Finset.mem_union_left _ hi), (h𝒮 τ hτ).2.2⟩
      have hb := hc1 y hy u hu z hz hzy 𝒮 h' D hD
      rw [min_eq_right hzy]
      have hX : 0 ≤ (N : ℝ) ^ 2 * y * z * z * u ^ 3 * (D : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hyp.le) hzp.le) hzp.le)
          (pow_nonneg hup.le 3)) (Nat.cast_nonneg _)
      have e : (C1 + C2) * (N : ℝ) ^ 2 * y * z * z * u ^ 3 * D =
          C1 * (N : ℝ) ^ 2 * y * z * z * u ^ 3 * D + C2 * ((N : ℝ) ^ 2 * y * z * z * u ^ 3 * D) := by
        ring
      linarith [mul_nonneg hC2.le hX]
    · have h' : ∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O2) ∧
          u ≤ spd F L back Z (τ 0) (τ 1) ∧ spd F L back Z (τ 0) (τ 1) ≤ 2 * u ∧
          L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y ∧
          Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) := fun τ hτ =>
        ⟨(h𝒮 τ hτ).1, fun i hi => (h𝒮 τ hτ).2.1 i (Finset.mem_union_right _ hi), (h𝒮 τ hτ).2.2⟩
      have hb := hc2 y hy u hu z hz hyz 𝒮 h' D hD
      rw [min_eq_left hyz.le]
      have hX : 0 ≤ (N : ℝ) ^ 2 * y * z * y * u ^ 3 * (D : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hyp.le) hzp.le) hyp.le)
          (pow_nonneg hup.le 3)) (Nat.cast_nonneg _)
      have e : (C1 + C2) * (N : ℝ) ^ 2 * y * z * y * u ^ 3 * D =
          C1 * (N : ℝ) ^ 2 * y * z * y * u ^ 3 * D + C2 * ((N : ℝ) ^ 2 * y * z * y * u ^ 3 * D) := by
        ring
      linarith [mul_nonneg hC1.le hX]

end ChaosF.Proofs
