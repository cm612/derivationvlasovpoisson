module

public import ChaosF.Section7.Proofs.ArrVisitProbe
public import ChaosF.Section4.Proofs.TubeSelection
public import ChaosF.Section4.Proofs.TestedProb

/-! # High-confidence bounds for disjoint fine visits -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

def arr_visit_bad {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (κ z U : ℝ) (k : ℕ) : Set (Config N) :=
  {Z | ∃ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧ ∀ e,
    Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
      spd F L back Z (M e 0) (M e 1) ≤ 2*U}

theorem arr_visit_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 1 ≤ κ) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ U : ℝ, scBf N / 4 ≤ U →
      ∀ z ∈ Icc (F.E.ε N) (scRho N),
      let k := ⌈C * (likelihoodScale N + (N:ℝ)^2 * scTau N * z^2 * U^4)⌉₊
      productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin k → Fin 2 → Fin N,
        Function.Injective (Function.uncurry M) ∧ ∀ e,
          Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
            spd F L back Z (M e 0) (M e 1) ≤ 2*U} ≤
        ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  obtain ⟨A,hA,N₀,hprobe⟩ := arr_visit_probe P hP Bs T pad Cf cf κ hκ
  let C := 1 + A*Real.exp (a+1)
  have hC₁ : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hA.le (Real.exp_nonneg _))
  refine ⟨C,zero_lt_one.trans_le hC₁,N₀,?_⟩
  intro F N L back hN h hstart hab hbl hT U hU z hz k
  let f := (N:ℝ)^2 * scTau N * z^2 * U^4
  let p := likelihoodScale N
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hp : 0 < p := by
    unfold p likelihoodScale
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by have := h.two; omega)) _
  have hk : C*(p+f) ≤ (k:ℝ) := Nat.le_ceil _
  have hpk : p ≤ (k:ℝ) :=
    ((le_add_of_nonneg_right hf).trans (le_mul_of_one_le_left (by positivity) hC₁)).trans hk
  have hk₀ : 0 < k := by exact_mod_cast hp.trans_le hpk
  have hsize : (A*f)*Real.exp (a+1) ≤ (k:ℝ) := calc
    _ = (A*Real.exp (a+1))*f := by ring
    _ ≤ C*f := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hf
    _ ≤ C*(p+f) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (by linarith)
    _ ≤ _ := hk
  refine (hprobe F N L back hN h hstart hab hbl hT U hU z hz k).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact (tube_factorial_exponential (A*f) a (mul_nonneg hA.le hf) k hk₀ hsize).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpk (neg_nonpos.mpr ha.le)))

/-- A common measurable good event avoids any polynomial-size collection of
the exceptional speed and radius tests. -/
theorem arr_visit_tail_family (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 1 ≤ κ) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ K : Finset (ℝ × ℝ), (K.card : ℝ) ≤ (N:ℝ)^10 →
      (∀ p ∈ K, p.1 ∈ Icc (F.E.ε N) (scRho N) ∧ scBf N / 4 ≤ p.2) →
      ∃ H : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) H ∧
        ∀ Z ∈ H, ∀ p ∈ K, Z ∉ arr_visit_bad F L back κ p.1 p.2
          ⌈C * (likelihoodScale N + (N:ℝ)^2 * scTau N * p.1^2 * p.2^4)⌉₊ := by
  classical
  obtain ⟨C,hC,N₁,htail⟩ := arr_visit_tail P hP Bs T pad Cf cf κ hκ (a+1) (by linarith)
  obtain ⟨N₂,hpoly⟩ := polynomial_paid_by_confidence 10 1 one_pos
  refine ⟨C,hC,N₁+N₂,?_⟩
  intro F N L back hN h hstart hab hbl hT K hK hpar
  let μ := productLaw F.E.f (L.I.from' back) N
  let p := likelihoodScale N
  let A := fun x : ℝ × ℝ => arr_visit_bad F L back κ x.1 x.2
    ⌈C*(p+(N:ℝ)^2*scTau N*x.1^2*x.2^4)⌉₊
  let D := ⋃ x ∈ K, A x
  let H := (toMeasurable μ D)ᶜ
  have hAi (x : ℝ × ℝ) (hx : x ∈ K) :
      μ (A x) ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) :=
    htail F N L back (by omega) h hstart hab hbl hT _ (hpar x hx).2 _ (hpar x hx).1
  refine ⟨H,⟨(measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · change μ (toMeasurable μ D)ᶜᶜ ≤ _
    rw [compl_compl,measure_toMeasurable,one_mul]
    calc
      μ D ≤ ∑ x ∈ K, μ (A x) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ K, ENNReal.ofReal (Real.exp (-(a+1)*p)) := Finset.sum_le_sum hAi
      _ = ENNReal.ofReal ((K.card:ℝ)*Real.exp (-(a+1)*p)) := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp p*Real.exp (-(a+1)*p)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hK.trans (by simpa only [one_mul] using hpoly N (by omega))) (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro Z hZ x hx hbad
    exact hZ (subset_toMeasurable μ D (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hbad⟩⟩))

end ChaosF.Proofs
