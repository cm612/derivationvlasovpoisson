module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxuB

/-! # Closure properties of the symbol classes and of `Good` for the gliding hump -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The Japanese bracket is at least one. -/
lemma mxu_one_le_br (z : Phase) : 1 ≤ japaneseBracket z := by
  unfold japaneseBracket
  rw [Real.one_le_sqrt]
  linarith [phaseNormSq_nonneg z]

/-- The Japanese bracket is nonnegative. -/
lemma mxu_br_nonneg (z : Phase) : 0 ≤ japaneseBracket z :=
  zero_le_one.trans (mxu_one_le_br z)

/-- A function of class `C^∞` is of class `C^n` for each finite `n`. -/
lemma mxu_cd_nat {g : Phase → Pos} (h : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    ContDiff ℝ (n : WithTop ℕ∞) g :=
  h.of_le (by exact_mod_cast le_top)

/-- Sums of symbols with uniform polynomial bounds have uniform polynomial bounds. -/
lemma mxu_upsb_add {T : ℝ} {a b : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    (hb : UniformPolynomialSymbolBounds T b) :
    UniformPolynomialSymbolBounds T (a + b) where
  smooth s hs := (ha.smooth s hs).add (hb.smooth s hs)
  continuous := ha.continuous.add hb.continuous
  continuous_iteratedFDeriv n hn := by
    refine ((ha.continuous_iteratedFDeriv n hn).add (hb.continuous_iteratedFDeriv n hn)).congr
      fun p hp => ?_
    have hA := mxu_cd_nat (ha.smooth p.1 hp.1) n
    have hB := mxu_cd_nat (hb.smooth p.1 hp.1) n
    show iteratedFDeriv ℝ n (a p.1 + b p.1) p.2 =
      iteratedFDeriv ℝ n (a p.1) p.2 + iteratedFDeriv ℝ n (b p.1) p.2
    exact iteratedFDeriv_add_apply hA.contDiffAt hB.contDiffAt
  bound n := by
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := ha.bound n
    obtain ⟨k₂, C₂, hC₂, h₂⟩ := hb.bound n
    refine ⟨k₁ + k₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun s hs z => ?_⟩
    have hA := mxu_cd_nat (ha.smooth s hs) n
    have hB := mxu_cd_nat (hb.smooth s hs) n
    have e : iteratedFDeriv ℝ n ((a + b) s) z =
        iteratedFDeriv ℝ n (a s) z + iteratedFDeriv ℝ n (b s) z :=
      iteratedFDeriv_add_apply hA.contDiffAt hB.contDiffAt
    have hb1 : japaneseBracket z ^ k₁ ≤ japaneseBracket z ^ (k₁ + k₂) :=
      pow_le_pow_right₀ (mxu_one_le_br z) (Nat.le_add_right _ _)
    have hb2 : japaneseBracket z ^ k₂ ≤ japaneseBracket z ^ (k₁ + k₂) :=
      pow_le_pow_right₀ (mxu_one_le_br z) (Nat.le_add_left _ _)
    rw [e]
    calc ‖iteratedFDeriv ℝ n (a s) z + iteratedFDeriv ℝ n (b s) z‖
        ≤ ‖iteratedFDeriv ℝ n (a s) z‖ + ‖iteratedFDeriv ℝ n (b s) z‖ := norm_add_le _ _
      _ ≤ C₁ * japaneseBracket z ^ (k₁ + k₂) + C₂ * japaneseBracket z ^ (k₁ + k₂) :=
        add_le_add ((h₁ s hs z).trans (mul_le_mul_of_nonneg_left hb1 hC₁))
          ((h₂ s hs z).trans (mul_le_mul_of_nonneg_left hb2 hC₂))
      _ = (C₁ + C₂) * japaneseBracket z ^ (k₁ + k₂) := by ring

/-- Scalar multiples of symbols with uniform polynomial bounds have uniform polynomial bounds. -/
lemma mxu_upsb_smul {T : ℝ} {a : ℝ → Phase → Pos} (r : ℝ)
    (ha : UniformPolynomialSymbolBounds T a) :
    UniformPolynomialSymbolBounds T (r • a) where
  smooth s hs := (ha.smooth s hs).const_smul (R := ℝ) r
  continuous := ContinuousOn.const_smul (M := ℝ) ha.continuous r
  continuous_iteratedFDeriv n hn := by
    refine (ContinuousOn.const_smul (M := ℝ) (ha.continuous_iteratedFDeriv n hn) r).congr
      fun p hp => ?_
    have hA := mxu_cd_nat (ha.smooth p.1 hp.1) n
    show iteratedFDeriv ℝ n (r • a p.1) p.2 = r • iteratedFDeriv ℝ n (a p.1) p.2
    exact iteratedFDeriv_const_smul_apply (R := ℝ) hA.contDiffAt
  bound n := by
    obtain ⟨k, C, hC, h⟩ := ha.bound n
    refine ⟨k, ‖r‖ * C, mul_nonneg (norm_nonneg r) hC, fun s hs z => ?_⟩
    have hA := mxu_cd_nat (ha.smooth s hs) n
    show ‖iteratedFDeriv ℝ n (r • a s) z‖ ≤ ‖r‖ * C * japaneseBracket z ^ k
    rw [iteratedFDeriv_const_smul_apply (R := ℝ) hA.contDiffAt, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h s hs z) (norm_nonneg r)

/-- Sums of admissible symbols are admissible. -/
lemma mxu_adm_add {T : ℝ} {a b : ℝ → Phase → Pos} (ha : MxuAdm T a) (hb : MxuAdm T b) :
    MxuAdm T (a + b) :=
  ⟨mxu_upsb_add ha.1 hb.1, fun s hs => by
    show a s + b s = 0
    rw [ha.2 s hs, hb.2 s hs, add_zero]⟩

/-- Scalar multiples of admissible symbols are admissible. -/
lemma mxu_adm_smul {T : ℝ} {a : ℝ → Phase → Pos} (r : ℝ) (ha : MxuAdm T a) :
    MxuAdm T (r • a) :=
  ⟨mxu_upsb_smul r ha.1, fun s hs => by
    show r • a s = 0
    rw [ha.2 s hs, smul_zero]⟩

/-- The zero symbol is admissible. -/
lemma mxu_adm_zero (T : ℝ) : MxuAdm T 0 := by
  obtain ⟨a, ha⟩ := exists_uniformPolynomialSymbolBounds T
  refine ⟨?_, fun s _ => rfl⟩
  simpa using mxu_upsb_smul (0 : ℝ) ha

/-- Uniform polynomial bounds transfer to a symbol agreeing with it on the time interval. -/
lemma mxu_upsb_congr {T : ℝ} {a b : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    (hab : ∀ s ∈ profileTimeInterval T, b s = a s) : UniformPolynomialSymbolBounds T b where
  smooth s hs := by
    rw [hab s hs]
    exact ha.smooth s hs
  continuous := ha.continuous.congr fun p hp => by
    show b p.1 p.2 = a p.1 p.2
    rw [hab p.1 hp.1]
  continuous_iteratedFDeriv n hn := (ha.continuous_iteratedFDeriv n hn).congr fun p hp => by
    show iteratedFDeriv ℝ n (b p.1) p.2 = iteratedFDeriv ℝ n (a p.1) p.2
    rw [hab p.1 hp.1]
  bound n := by
    obtain ⟨k, C, hC, h⟩ := ha.bound n
    exact ⟨k, C, hC, fun s hs z => by rw [hab s hs]; exact h s hs z⟩

/-- The symbol cut off to the time interval. -/
lemma mxu_trunc_of_mem {T : ℝ} (a : ℝ → Phase → Pos) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    mxuTrunc T a s = a s := by
  funext z
  simp [mxuTrunc, hs]

/-- The cut-off symbol vanishes outside the time interval. -/
lemma mxu_trunc_of_not_mem {T : ℝ} (a : ℝ → Phase → Pos) {s : ℝ}
    (hs : s ∉ profileTimeInterval T) : mxuTrunc T a s = 0 := by
  funext z
  simp [mxuTrunc, hs]

/-- The cut-off of an admissible symbol is admissible, with the same bounds on the interval. -/
lemma mxu_adm_trunc {T : ℝ} {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a) :
    MxuAdm T (mxuTrunc T a) :=
  ⟨mxu_upsb_congr ha (fun _ hs => mxu_trunc_of_mem a hs),
    fun _ hs => mxu_trunc_of_not_mem a hs⟩

/-- The zero symbol satisfies the order-zero bound with any nonnegative constants. -/
lemma mxu_bd_zero (T : ℝ) (k : ℕ → ℕ) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) {q : ℝ} (hq : 0 ≤ q) :
    MxuBd T k C q 0 := by
  refine ⟨fun s _ => rfl, fun n s _ z => ?_⟩
  show ‖iteratedFDeriv ℝ n (0 : Phase → Pos) z‖ ≤ q * (C n * japaneseBracket z ^ k n)
  have hC' := hC n
  have hbr := mxu_br_nonneg z
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · show ‖iteratedFDeriv ℝ n (fun _ : Phase => (0 : Pos)) z‖ ≤ _
    rw [iteratedFDeriv_const_of_ne hn.ne' (0 : Pos)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- A cut-off symbol satisfies the order-zero bound with constant one. -/
lemma mxu_bd_trunc {T : ℝ} {k : ℕ → ℕ} {C : ℕ → ℝ} {a : ℝ → Phase → Pos}
    (hb : ∀ n, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (a s) z‖ ≤ C n * japaneseBracket z ^ k n) :
    MxuBd T k C 1 (mxuTrunc T a) :=
  ⟨fun s hs => mxu_trunc_of_not_mem a hs, fun n s hs z => by
    rw [mxu_trunc_of_mem a hs, one_mul]
    exact hb n s hs z⟩

/-- Increasing the constant of `Good` preserves it. -/
lemma mxu_good_mono {T : ℝ} {f : ℝ → Phase → ℝ} {ε : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    {a : ℝ → Phase → Pos} {C D : ℝ} (h : Good T f ε S a C) (hCD : C ≤ D) :
    Good T f ε S a D := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨P, h1, h2, fun s hs Z => (h3 s hs Z).trans hCD, h4, fun s hs =>
    (h5 s hs).trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg N) _))⟩

/-- `Good` only depends on the symbol on the closed time interval `[0,T]`. -/
lemma mxu_good_congr {T : ℝ} {f : ℝ → Phase → ℝ} {ε : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} {x y : ℝ → Phase → Pos} {C : ℝ}
    (hxy : ∀ s ∈ Icc (0 : ℝ) T, x s = y s) (h : Good T f ε S x C) : Good T f ε S y C := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨P, h1, h2, h3, fun s hs => ?_, fun s hs => ?_⟩
  · have hk : symbolKernel 2 x s = symbolKernel 2 y s := by
      funext z z'
      simp only [symbolKernel, hxy s hs]
    have e : separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 x s) =
        separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 y s) := by
      rw [hk]
    have h4s := h4 s hs
    simp only [MicroIntegrable] at h4s ⊢
    rwa [e] at h4s
  · have e2 : B (N := N) f s (x s) (rieszKernel 2) = B (N := N) f s (y s) (rieszKernel 2) := by
      rw [hxy s hs]
    have h5s := h5 s hs
    rwa [e2] at h5s

end RieszChaos.ProofsB.Mxw
