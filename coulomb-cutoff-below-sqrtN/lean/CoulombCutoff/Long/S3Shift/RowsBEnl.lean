module

public import CoulombCutoff.Long.S3Shift.RowsBEnlAux

/-!
# Row bound for the enlarged kernel `B⁺` (rev3 §3.2, `eq:rowsB`; B.3.4)

`rowsBEnl_core`: on `eq:occ`, with parameter `A`, `max_i B⁺_i ≾ m M_1` for the enlarged kernel
`B⁺ = bPairEnl` (support `|R_{-s}| ≤ 8m`, rev3 L959 "any fixed enlargement of the support"). It is
used for `eq:rowsB` itself (`rowsBPlus_core`, by `B^+_{ik} ≤ B⁺_{ik}` with the constant doubled,
`RowsBAux.lean`) and for `eq:quadrows` and the rows at the new points (`QuadrowsAux.lean`).
Moved verbatim (statement unchanged) from `QuadrowsAux.lean`.

The pieces are in `RowsBEnlAux.lean` (see its module docstring for the route and the differences
from the paper).

Main declarations: `rowsBEnl_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Row bound for the enlarged `B⁺`** (rev3 L966-979 with L959; B.3.4): for every `C > 0`, ball
factor `C₁ > 0` and `C₂`, `σ > 0` and `A ≥ 1` there are `C_σ`, `N₀` such that for `N ≥ N₀`, every
solution and `t ∈ [0, T]`, outside `μ_t^{⊗N}`-(outer) probability `e^{-A p}`, `eq:occ` implies
`B⁺_i ≤ C_σ L^σ m M_1` for all `i` (`B⁺ = bPairEnl`, support `|R| ≤ 8m`).

Proof (the paper's route, pieces in `RowsBEnlAux.lean`): split each row into fast pairs
`|u| > 1` and slow pairs `|u| ≤ 1`. Outside the two exceptional sets of `rbe_fast_rows` and
`rbe_close_count` (radius `ρ = 2 C₃ m`), each of probability `≤ e^{-(A p + log 2)}`, the fast part is
`≤ C_f (L^σ m² + (A p + log 2 + log N)/(N ε))` and every row has `O(A p + log N)` neighbours within
`ρ`; the slow part is bounded on `eq:occ` by `rbe_slow_row` (pair bounds `rbe_pair_speed`,
`rbe_pair_support`, `AvgCtx.rbeBPairEnl_le_triv`; `ρ < C₁ η` since `m M_1 ≪ η`); the exponent
arithmetic is `rbe_exponents`, `largecost_inequalities`, and the terms are collected by
`rbe_row_arith`. -/
theorem rowsBEnl_core :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)} := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb C₁ C₂ hC₁ σ hσ A hA
  obtain ⟨C₃s, hC₃s, N₁, Hs⟩ := rbe_pair_speed ω T β c κ W n fin ϕ Cg hD χ hχ
  obtain ⟨C₃x, hC₃x, N₂, Hx⟩ := rbe_pair_support ω T β c κ W n fin ϕ Cg hD χ hχ
  obtain ⟨Cf, hCf, N₃, Hf⟩ := rbe_fast_rows ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨K, hK, Hc⟩ := rbe_close_count ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cl, hCl, hlog⟩ := log_sq_le_lScale hσ
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨N₄, hN₄⟩ := eventually_le_lScale_rpow (2 * C₃x / C₁ + 1) hcL
  set C₂' := max C₂ 0 with hC₂'
  have hC₂'0 : 0 ≤ C₂' := le_max_right _ _
  set K₈ := K * (2 * C₃x) ^ 3 with hK₈
  have hK₈0 : 0 ≤ K₈ := by positivity
  refine ⟨Cf * (A + 2 + Cl) + 10 * C₂' * Cb * Cl +
      8 * (K₈ + A + 2) * Cl * (16 * C₂') ^ (1 / 3 : ℝ) * C₃s * Cb,
    max (max (max N₁ N₂) (max N₃ N₄)) 3, ?_⟩
  intro f φ hsol N hN t ht
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hN)
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hN)
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hN)
  have hN3' : 3 ≤ N := le_trans (le_max_right _ _) hN
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set p := pLong β κ N with hpd
  set L := lScale N with hLd
  set η := etaScale β N with hηd
  obtain ⟨hε, -, hm0, hm1⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  obtain ⟨hL15, hMM, hM₁, hp1, hpX, hQ⟩ :=
    rbe_exponents hD.beta_mem hD.kappa_mem (N := N) (by omega)
  obtain ⟨-, -, -, -, -, hmη, -, hNm3, -, -⟩ := HL N (by omega)
  have hlogN : 1 ≤ Real.log N := one_le_log_of_three_le hN3'
  have hℓ2 := hlog N (by omega)
  have hL1 : 1 ≤ L := lScale_one_le (by omega)
  have hL0 : 0 < L := by linarith
  have hLσ : 1 ≤ L ^ σ := Real.one_le_rpow hL1 hσ.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη0 : 0 < η := Real.rpow_pos_of_pos (mul_pos hNpos hε) _
  -- the close radius is below the occupation radius
  set ρ := 2 * C₃x * m with hρd
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ < C₁ * η := by
    set q := L ^ cL with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hL0 _
    have hqinv : L ^ (-cL) = q⁻¹ := Real.rpow_neg hL0.le _
    have hmM : m ≤ m * M1Long β N := le_mul_of_one_le_right hm0.le hM₁
    have h1 : m ≤ q⁻¹ * η := hmM.trans (hqinv ▸ hmη)
    have h2 : q * m ≤ η := by
      have := mul_le_mul_of_nonneg_left h1 hq0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at this
    have h3 : 2 * C₃x + C₁ ≤ C₁ * q := by
      have := mul_le_mul_of_nonneg_left (hN₄ N hN4) hC₁.le
      rw [mul_add, mul_div_cancel₀ _ hC₁.ne', mul_one] at this
      exact this
    nlinarith
  -- the two exceptional sets
  set s := A * p + Real.log 2 with hsd
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have : 0 ≤ A * p := by nlinarith
    linarith
  have hFb := Hf f φ hsol N hN3 t ht s hs0
  have hCb' := Hc f φ hsol N (by omega) t ht ρ hρ0 s hs0
  unfold ParamExceptionalAt
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hFb hCb').trans (le_of_eq ?_)))
  · rintro Z ⟨hocc, hnot⟩
    by_contra hZ
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hZ
    obtain ⟨hZf, hZc⟩ := hZ
    apply hnot
    intro i
    set Bk : Phase → Phase → ℝ := fun z z' => cx.bPairEnl Cb ε N m t z z' with hBk
    have hsplit : cx.bRowEnl Cb ε m t Z i =
        ∑ k ∈ Finset.univ.erase i, (if 1 < ‖(Z i).2 - (Z k).2‖ then Bk (Z i) (Z k) else 0) +
        ∑ k ∈ Finset.univ.erase i, (if 1 < ‖(Z i).2 - (Z k).2‖ then 0 else Bk (Z i) (Z k)) := by
      unfold AvgCtx.bRowEnl
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [hBk]
    rw [hsplit]
    have hS := rbe_slow_row hN3' Z hocc Bk hρ (Mm := Cb * m * MLong β N)
      (a := C₃s * Cb / ((N : ℝ) * ε))
      (P := 2 * ((N : ℝ) * (K * ρ ^ 3) + (s + Real.log N)))
      (by unfold MLong; positivity) (by positivity) (by positivity)
      (fun z z' => cx.rbeBPairEnl_nonneg hCb.le hε.le N hm0.le t z z')
      (fun z z' => cx.rbeBPairEnl_le_triv hCb.le hε N hm0.le t z z')
      (fun z z' hu => by
        rw [div_div]; exact Hs f φ hsol N hN1 t ht Cb hCb.le z z' hu)
      (fun z z' hB hu => (Hx f φ hsol N hN2 t ht Cb z z' hB).trans (by
        have : 1 + ‖z.2 - z'.2‖ ≤ 2 := by linarith
        calc C₃x * m * (1 + ‖z.2 - z'.2‖) ≤ C₃x * m * 2 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = ρ := by rw [hρd]; ring)) i (hZc i)
    have hNK : (N : ℝ) * (K * ρ ^ 3) ≤ K₈ := by
      have hLc : L ^ (-cL) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have e : (N : ℝ) * (K * ρ ^ 3) = K₈ * ((N : ℝ) * m ^ 3) := by
        rw [hρd, hK₈]; ring
      rw [e]
      exact mul_le_of_le_one_right hK₈0 (hNm3.trans hLc)
    refine rbe_row_arith (Cl := Cl) (L15 := L ^ (-15 : ℝ)) hCf hC₂'0 hCb.le hC₃s.le hK₈0
      (by linarith) hlogN hℓ2 hLσ hm0.le hm1 (by unfold MLong; positivity) hMM hM₁ hp1 hpX
      (by positivity) hQ hL15 ?_ (by positivity) ?_ hS
    · have := hZf i
      simpa [hsd, add_assoc] using this
    · show 2 * ((N : ℝ) * (K * ρ ^ 3) + (s + Real.log N)) ≤
        2 * (K₈ + (A * p + Real.log 2 + Real.log N))
      rw [hsd]; linarith
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    congr 1
    rw [hsd, neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
    ring

end CoulombCutoff
