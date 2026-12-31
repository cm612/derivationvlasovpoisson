module

public import RieszChaos.ProofsB.CutTransport.FinB2b
public import RieszChaos.ProofsB.S11Main02

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.CutBIII

/-! ## Part FB, step B4: the off-ball bound `hOff` for symbol trials -/

/-- **Item FB**: the off-ball part of the good integrand is bounded by `N^η` times the
transcost bound, for every radius `N^δ` with `δ > 0`. This is the hypothesis `hOff` of
`gfs_good_bound_symbol` for a symbol trial. -/
theorem fib_off (D : CutTrial) (hF : ∀ N : ℕ, D.F N = D.g) (hBase : BaseProfile D.α D.T D.g)
    (Aph : ℝ → Phase → Pos) (hA : UniformPolynomialSymbolBounds D.T Aph)
    (hDa : ∀ N : ℕ, D.a N = Aph) (n : ℕ) (K : ℕ → ℝ) :
    ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        gfsOffPart D ((N : ℝ) ^ δ) D.a n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N := by
  intro δ hδ η hη
  have hSym := cutSymbolGrowth_of_cutTrial D
  obtain ⟨C0, K0, hC0, hCrude⟩ := cut_LT_crude_poly_uniform_trial D n hSym
  have hα2 : D.α ≤ 2 := alpha_le_two_of_row_d_le D.hrow D.hd
  obtain ⟨Cb, hCb0, Dx, hIbad⟩ :=
    fib_Ibad D.T D.α D.F D.hα hα2 hSym.exp (cutLawDecay_of_cutTrial D) K0
  have hPr := fib_prob D hBase n δ hδ Dx
  have hgood := PB.m1_good_meas_of_trial D
  refine ⟨C0 * Cb, mul_nonneg hC0 hCb0, 0, ?_⟩
  filter_upwards [hCrude, hPr, hgood, eventually_ge_atTop (1 : ℕ)] with N hCN hPN hGN hN1
  intro s hs
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  have hH0 : 0 ≤ signH D.row N := (signH_pos'' D.row hN1).le
  have hH1 : signH D.row N ≤ 1 := signH_le_one'' D.row D.hrow hN1
  have hK0nn : (0 : ℝ) ≤ (N : ℝ) ^ K0 := Real.rpow_nonneg hN0.le _
  have hCb1 : (0 : ℝ) ≤ (N : ℝ) ^ (-(3 + K0)) := Real.rpow_nonneg hN0.le _
  set X : ℝ := C0 * (N : ℝ) ^ K0 * (Cb * (N : ℝ) ^ (-(3 + K0))) with hXdef
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg hC0 hK0nn) (mul_nonneg hCb0 hCb1)
  -- the off-ball inner integral is bounded by `X` for every `u`
  have hpt : ∀ i j : Fin N, i < j →
      ∫ u in (0 : ℝ)..(signH D.row N), ∫ Z : Config N,
        gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z ∂(productLaw (D.F N) s N) ≤ X := by
    intro i j hij
    have hu_bd : ∀ u ∈ Set.Ioo (0 : ℝ) (signH D.row N),
        ∫ Z : Config N, gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z
          ∂(productLaw (D.F N) s N) ≤ X := by
      intro u hu
      have hfun : ∫ Z : Config N, gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z
            ∂(productLaw (D.F N) s N) =
          ∫ Z : Config N, (fibE D ((N : ℝ) ^ δ) n s i j u).indicator (fun Z : Config N =>
            (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) Z ∂(productLaw (D.F N) s N) := by
        congr 1
        funext Z
        exact fib_offInt_eq D ((N : ℝ) ^ δ) (D.a N) n s i j u Z
      rw [hfun]
      have hE := fib_meas_E D ((N : ℝ) ^ δ) n s i j u (hGN s hs)
      have hPE := hPN s hs i j (ne_of_lt hij) u (Set.Ioo_subset_Icc_self hu)
      obtain ⟨hInt, hbd⟩ := hIbad N hN1 s hs (fibE D ((N : ℝ) ^ δ) n s i j u) hE hPE
      have hinner := fib_inner_le D n hSym.exp hN1 s i j hu.1
        (fibE D ((N : ℝ) ^ δ) n s i j u) hE hC0 (hCN s hs i j (ne_of_lt hij) u hu) hInt
      calc _ ≤ C0 * (N : ℝ) ^ K0 * ∫ Z in fibE D ((N : ℝ) ^ δ) n s i j u,
              cutCrudeWeight hSym.exp Z * crudeH D.α Z ∂(productLaw (D.F N) s N) := hinner
        _ ≤ C0 * (N : ℝ) ^ K0 * (Cb * (N : ℝ) ^ (-(3 + K0))) :=
            mul_le_mul_of_nonneg_left hbd (mul_nonneg hC0 hK0nn)
        _ = X := rfl
    have hint := intervalIntegral_le_of_pointwise_le_Ioo (f := fun u : ℝ =>
        ∫ Z : Config N, gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z
          ∂(productLaw (D.F N) s N))
      (g := fun _ : ℝ => X) hH0 hu_bd (fun _ _ => hX0) intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hXle : (signH D.row N - 0) * X ≤ X := by nlinarith
    linarith
  -- sum over the pairs
  have hsum : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N), ∫ Z : Config N,
        gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z ∂(productLaw (D.F N) s N) ≤
      (N : ℝ) * ((N : ℝ) * X) := by
    calc _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), X :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            hpt i j (Finset.mem_filter.mp hj).2
      _ ≤ ∑ _i : Fin N, (N : ℝ) * X := Finset.sum_le_sum fun i _ => by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), X
              ≤ ∑ _j : Fin N, X :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => hX0)
            _ = (N : ℝ) * X := by simp
      _ = (N : ℝ) * ((N : ℝ) * X) := by simp
  have hNX : (N : ℝ) * X = C0 * Cb * (N : ℝ) ^ (-2 : ℝ) := by
    rw [hXdef]
    have e : (N : ℝ) * ((N : ℝ) ^ K0 * (N : ℝ) ^ (-(3 + K0))) = (N : ℝ) ^ (-2 : ℝ) := by
      have h1 : (N : ℝ) ^ (-2 : ℝ) = (N : ℝ) ^ ((1 : ℝ) + (K0 + -(3 + K0))) := by
        congr 1; ring
      rw [h1, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    calc (N : ℝ) * (C0 * (N : ℝ) ^ K0 * (Cb * (N : ℝ) ^ (-(3 + K0))))
        = C0 * Cb * ((N : ℝ) * ((N : ℝ) ^ K0 * (N : ℝ) ^ (-(3 + K0)))) := by ring
      _ = C0 * Cb * (N : ℝ) ^ (-2 : ℝ) := by rw [e]
  have hTB := transcostBound_ge_pow_neg D.row D.hrow hN1
  have hTB0 : 0 ≤ transcostBound D.row N := transcostBound_nonneg D.row D.hrow hN1
  have hNη : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hN1) hη.le
  have h2 : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ η * transcostBound D.row N := by
    have : transcostBound D.row N ≤ (N : ℝ) ^ η * transcostBound D.row N :=
      le_mul_of_one_le_left hTB0 hNη
    linarith
  unfold gfsOffPart
  calc (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH D.row N), ∫ Z : Config N,
            gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * ((N : ℝ) * X)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (N : ℝ) * X := by field_simp
    _ = C0 * Cb * (N : ℝ) ^ (-2 : ℝ) := hNX
    _ ≤ C0 * Cb * ((N : ℝ) ^ η * transcostBound D.row N) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hCb0)
    _ = C0 * Cb * (K N + 1) ^ 0 * (N : ℝ) ^ η * transcostBound D.row N := by
        simp only [pow_zero, mul_one]
        ring

end RieszChaos.ProofsB.GfsSplit
