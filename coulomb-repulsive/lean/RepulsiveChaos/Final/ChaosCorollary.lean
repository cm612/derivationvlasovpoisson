module

public import RepulsiveChaos.Final.Headline

/-! # Part D: the chaos corollary (TeX L129-131)

TeX, `coulomb-repulsive/Coulomb-repulsive.tex`, L129-131 (the remark after `I:result`):
```
\begin{remark}
The estimate gives convergence in total variation for
$m=o(N^{5/6+\delta/8})$. For fixed $\delta$ the proof applies to any
$0<\sigma_*<\delta/2$ by Lemma~\ref{IV:lem:fast} and the final
choice of exponents.
```

`repulsive_chaos`: for a fixed solution `f` of `RepulsiveData`, every `m(N)` with `1 ≤ m(N) ≤ N` and
`m(N) = o(N^{5/6+δ/8})`, the total variation distance between the `m(N)`-marginal of the particle law and
`f_t^{⊗m(N)}` tends to `0`, uniformly for `t ∈ [0,T]`; the range is `0 < σ < δ/2` of `repulsive_main_extended`. -/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology

/-- The scale identity behind the chaos corollary: `likelihoodScale δ N / N = 1 / N^(5/6+δ/8)` for `N ≥ 1`. -/
theorem ext_scale_div (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    likelihoodScale δ N / (N : ℝ) = 1 / (N : ℝ) ^ (5 / 6 + δ / 8) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < (N : ℝ) ^ (5 / 6 + δ / 8) := Real.rpow_pos_of_pos hN0 _
  have h1 : (N : ℝ) ^ (5 / 6 + δ / 8) * (N : ℝ) ^ (1 / 6 - δ / 8) = (N : ℝ) := by
    rw [← Real.rpow_add hN0]
    have e : 5 / 6 + δ / 8 + (1 / 6 - δ / 8) = (1 : ℝ) := by ring
    rw [e, Real.rpow_one]
  unfold likelihoodScale
  rw [div_eq_div_iff hN0.ne' hp.ne']
  linear_combination h1

/-- **Chaos corollary (TeX L129-131).** For `0 < σ < δ/2`, a fixed solution `f` with `RepulsiveData` and
`m(N) = o(N^{5/6+δ/8})`, `1 ≤ m(N) ≤ N`: the total variation of the `m(N)`-marginal to `f_t^{⊗m(N)}` tends to `0`,
uniformly on `[0,T]`. The constants of `repulsive_main_extended` do not depend on `N`, `m`, `t`. -/
theorem repulsive_chaos (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata)
    (f : ℝ → Phase → ℝ) (hf : RepulsiveData T pad Cdata cdata f) (m : ℕ → ℕ)
    (hm₁ : ∀ N : ℕ, 1 ≤ N → 1 ≤ m N) (hm : ∀ N : ℕ, 1 ≤ N → m N ≤ N)
    (hlim : Tendsto (fun N : ℕ => (m N : ℝ) / (N : ℝ) ^ (5 / 6 + δ / 8)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : 1 ≤ N, N₀ ≤ N → ∀ t ∈ Icc 0 T,
      tvDist (marginal (particleLaw (N := N) δ σ f t) (m N) (hm N hN)) (productLaw f t (m N)) / 2 ≤ ε := by
  obtain ⟨C, c, hC', _, h⟩ := repulsive_main_extended δ σ T pad Cdata cdata hδ hδ' hσ hσ' hT hpad hC hc
  intro ε hε
  have hpos : (0 : ℝ) < (ε / C) ^ 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨N₀, fun N hN hNN t ht => ((h f hf N hN).2.2.2 (m N) (hm₁ N hN) (hm N hN) t ht).trans ?_⟩
  have hk : (m N : ℝ) * likelihoodScale δ N / (N : ℝ) = (m N : ℝ) / (N : ℝ) ^ (5 / 6 + δ / 8) := by
    rw [mul_div_assoc, ext_scale_div δ N hN, mul_one_div]
  rw [hk]
  have h1 : Real.sqrt ((m N : ℝ) / (N : ℝ) ^ (5 / 6 + δ / 8)) ≤ ε / C :=
    Real.sqrt_le_iff.2 ⟨by positivity, (hN₀ N hNN).le⟩
  calc C * Real.sqrt ((m N : ℝ) / (N : ℝ) ^ (5 / 6 + δ / 8)) ≤ C * (ε / C) :=
        mul_le_mul_of_nonneg_left h1 hC'.le
    _ = ε := by field_simp

end RepulsiveChaos
