module

public import ChaosF.Section9.Proofs.MacB

/-! # Macro score assembly, C: the statement `macro_score` from the node inputs

The inputs are the frozen node statements `ready_tested`, `exists_long_history`, `long_score`,
`long_compare`, and the uniform form `mac_long_conc_uniform` of `long_conclusion`. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc Block Entries)
open S9 Set

abbrev MacReadyInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a) (m₁ : ℕ) (κ₀ : ℝ) (hκ₀ : 0 < κ₀) (𝒵₀ : Finset ℝ) (h𝒵 : ∀ x ∈ 𝒵₀, 0 < x),
    ∃ P : Pm, P.Big m₁ κ₀ 𝒵₀ ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ g < nSteps (longLen T N) te, ∃ (k : ℝ) (O : Finset (Fin N)),
        (O.card : ℝ) ≤ P.γ / 4 * k ∧ Ready P (longBlock E Z te g k O) T pad Cf cf E.f

abbrev MacHistInput : Prop :=
  ∀ {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N), Physical D T pad f → 0 < D.k →
    ∃ H : Entries N, IsHistory D H

abbrev MacConcInput : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos), ∃ C : ℝ, 0 < C ∧
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧
      ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        (D.O.card : ℝ) ≤ P.γ / 4 * D.k →
        ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k ∧
          extB D H D.tf + extU D H H.len D.tf ≤ C * (D.k * sc xT N) ∧
          deferred R E Z te D H D.tf ≤ (N : ℝ) ^ (-c) * (D.k * sc xT N)

abbrev MacScoreInput : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (Ce : ℝ) (hCe : 0 < Ce), ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = E.ζ → D.β = E.β → D.φ = E.φ → Ready P D T pad Cf cf E.f → ∀ H : Entries N, IsHistory D H →
        ((before D H H.len).card : ℝ) ≤ D.k →
        extB D H D.tf + extU D H H.len D.tf ≤ Ce * (D.k * sc xT N) →
        |setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N)

abbrev MacCompareInput : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos), ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        (D.O.card : ℝ) ≤ P.γ / 4 * D.k → ∀ H : Entries N, IsHistory D H →
          |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / longN T N = g), R.scoreWork E Z te l - setWork E D (before D H H.len)| ≤
            (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N)

/-- Powers of `N` eventually exceed `2`. -/
theorem mac_rpow_ge (c : ℝ) (hc : 0 < c) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ (N : ℝ) ^ c := by
  have ht := (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 2)
  exact ⟨N₀, fun N hN => h N hN⟩

/-- The absorption of the factor `2` in the two score bounds. -/
theorem mac_absorb_bound (N : ℝ) (hN : 1 ≤ N) (X a b c cs cm : ℝ) (hX : 0 ≤ X) (hc : 0 < c)
    (h2 : 2 ≤ N ^ c) (hcs : 2 * c ≤ cs) (hcm : 2 * c ≤ cm)
    (ha : |a| ≤ N ^ (-cm) * X) (hb : |b| ≤ N ^ (-cs) * X) : |a + b| ≤ N ^ (-c) * X := by
  have hN0 : 0 < N := by linarith
  have hy : 0 ≤ N ^ (-c) := Real.rpow_nonneg hN0.le _
  have hm : N ^ (-cm) ≤ N ^ (-(2 * c)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hs : N ^ (-cs) ≤ N ^ (-(2 * c)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hsq : N ^ (-(2 * c)) = N ^ (-c) * N ^ (-c) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hprod : N ^ (-c) * N ^ c = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hy2 : 2 * N ^ (-c) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 hy
    linarith
  have hA2 : |a| ≤ N ^ (-c) * N ^ (-c) * X := by
    refine le_trans ha ?_
    rw [← hsq]; exact mul_le_mul_of_nonneg_right hm hX
  have hB2 : |b| ≤ N ^ (-c) * N ^ (-c) * X := by
    refine le_trans hb ?_
    rw [← hsq]; exact mul_le_mul_of_nonneg_right hs hX
  have hfin : 2 * (N ^ (-c) * N ^ (-c)) * X ≤ N ^ (-c) * X := by
    calc 2 * (N ^ (-c) * N ^ (-c)) * X = (2 * N ^ (-c)) * (N ^ (-c) * X) := by ring
      _ ≤ 1 * (N ^ (-c) * X) := mul_le_mul_of_nonneg_right hy2 (mul_nonneg hy hX)
      _ = N ^ (-c) * X := one_mul _
  linarith [abs_add_le a b]

/-- The filter of the long intervals inside the blocks is empty beyond the last long interval. -/
theorem mac_nsteps_empty (T : ℝ) (N : ℕ) (te : ℝ) (hT : 0 < T) (hN : 2 ≤ N) (l : ℕ)
    (hl : l < nSteps (blockLen T N) te) : l / longN T N < nSteps (longLen T N) te := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsc : 0 < scBigH N := by
    unfold scBigH powScale; exact Real.rpow_pos_of_pos hN0 _
  have hpS : 0 < powScale (-160558) N := by
    unfold powScale; exact Real.rpow_pos_of_pos hN0 _
  have hb : 0 < blockLen T N := by
    unfold blockLen
    exact div_pos hT (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos hT hsc)))
  have hn : 0 < longN T N := by
    unfold longN
    exact Nat.ceil_pos.mpr (div_pos hpS hb)
  have hl' : (l : ℝ) < te / blockLen T N := by
    unfold nSteps at hl; exact Nat.lt_ceil.mp hl
  unfold nSteps longLen
  apply Nat.lt_ceil.mpr
  have hq : ((l / longN T N : ℕ) : ℝ) * (longN T N : ℝ) ≤ (l : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self l (longN T N)
  have hlb : (l : ℝ) * blockLen T N < te := (lt_div_iff₀ hb).mp hl'
  rw [lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hb)]
  have h3 := mul_le_mul_of_nonneg_right hq hb.le
  calc ((l / longN T N : ℕ) : ℝ) * ((longN T N : ℝ) * blockLen T N)
      = (((l / longN T N : ℕ) : ℝ) * (longN T N : ℝ)) * blockLen T N := by ring
    _ ≤ (l : ℝ) * blockLen T N := h3
    _ < te := hlb

/-- Monotonicity of the tested predicate: a pointwise implication on the observation times. -/
theorem mac_tested_mono {N : ℕ} {E : Env} {a : ℝ} {mt : ℕ} {Q₁ Q₂ : (ℝ → Config N) → ℝ → Prop}
    (h : Tested (N := N) E a mt Q₁) (himp : ∀ Z te, te ∈ obsMesh E.T N → E.Solution Z → Q₁ Z te → Q₂ Z te) :
    Tested (N := N) E a mt Q₂ := by
  obtain ⟨𝒯, G, hcard, hG, hQ⟩ := h
  exact ⟨𝒯, G, hcard, hG, fun te hte Z hsol hs => himp Z te hte hsol (hQ te hte Z hsol hs)⟩

/-- **`macro:score`** assembled from the node inputs (L9911-9971, L11150-11178). -/
theorem mac_macro_score (hR : MacReadyInput) (hH : MacHistInput) (hCu : MacConcInput) (hS : MacScoreInput)
    (hCmp : MacCompareInput) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∀ g : ℕ, |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / ⌈powScale (-160558) N / blockLen T N⌉₊ = g), R.scoreWork E Z te l| ≤
          (N : ℝ) ^ (-c) * (likelihoodScale N * powScale (-160558) N) := by
  obtain ⟨C, hC0, m₁c, κc, hκc, 𝒵c, h𝒵c, hCc⟩ := hCu ζ hζ T pad Cf cf r hr
  obtain ⟨m₁s, κs, hκs, hSc⟩ := hS ζ hζ T pad Cf cf C hC0
  obtain ⟨m₁m, κm, hκm, 𝒵m, h𝒵m, hCm⟩ := hCmp ζ hζ T pad Cf cf r hr
  have h𝒵 : ∀ x ∈ 𝒵c ∪ 𝒵m, 0 < x := fun x hx => (Finset.mem_union.mp hx).elim (h𝒵c x) (h𝒵m x)
  obtain ⟨P, hP, mt, N₁, hQ⟩ := hR T pad Cf cf a ha (max (max m₁c m₁s) m₁m) (min (min κc κs) κm)
    (lt_min (lt_min hκc hκs) hκm) (𝒵c ∪ 𝒵m) h𝒵
  have hPc : P.Big m₁c κc 𝒵c := mac_big_mono hP ((le_max_left _ _).trans (le_max_left _ _))
    ((min_le_left _ _).trans (min_le_left _ _)) Finset.subset_union_left
  have hPs : P.Big m₁s κs ∅ := mac_big_mono hP ((le_max_right _ _).trans (le_max_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (Finset.empty_subset _)
  have hPm : P.Big m₁m κm 𝒵m := mac_big_mono hP (le_max_right _ _) (min_le_right _ _) Finset.subset_union_right
  obtain ⟨cc, hcc, Nc, hC'⟩ := hCc P hPc
  obtain ⟨cs, hcs, Ns, hS'⟩ := hSc P hPs
  obtain ⟨cm, hcm, Nm, hM'⟩ := hCm P hPm
  have hcpos : 0 < min cs cm / 2 := half_pos (lt_min hcs hcm)
  have h2c1 : 2 * (min cs cm / 2) ≤ cs := by linarith [min_le_left cs cm]
  have h2c2 : 2 * (min cs cm / 2) ≤ cm := by linarith [min_le_right cs cm]
  obtain ⟨Na, hNa⟩ := mac_rpow_ge (min cs cm / 2) hcpos
  refine ⟨min cs cm / 2, hcpos, mt, max N₁ (max Nc (max Ns (max Nm Na))), ?_⟩
  intro E hE hζE hT N hN hN2
  refine mac_tested_mono (hQ E hE hT N (by omega) hN2) ?_
  intro Z te hte hsol hQ1 R hRv g
  have hTpos : 0 < T := hT ▸ hE.data.T_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 0 < likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
  have hpS : 0 < powScale (-160558) N := by unfold powScale; exact Real.rpow_pos_of_pos hN0 _
  have hX : 0 ≤ likelihoodScale N * sc xT N := by
    unfold sc; exact mul_nonneg hL.le (Real.rpow_nonneg hN0.le _)
  have hpow : powScale (-160558) N = sc xT N := by norm_num [powScale, sc, xT]
  have hteI : te ∈ Icc 0 E.T := by
    obtain ⟨l, hl⟩ : ∃ l : ℕ, te = min E.T ((l : ℝ) * (N : ℝ) ^ (-10 : ℝ)) := hte
    rw [hl]
    exact ⟨le_min hE.data.T_pos.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)), min_le_left _ _⟩
  by_cases hg : g < nSteps (longLen T N) te
  · obtain ⟨k, O, hO, hRdy⟩ := hQ1 g hg
    have hover : Over pad Cf cf r E R Z te g (longBlock E Z te g k O) :=
      ⟨hE, hsol, hteI, by rw [hT]; exact hg, rfl, hRv⟩
    have hk : 0 < (longBlock E Z te g k O).k := lt_of_lt_of_le hL hRdy.k_low
    obtain ⟨H, hHist⟩ := hH hN2 _ hRdy.physical hk
    obtain ⟨hcount, hext, -⟩ :=
      hC' E hζE hT N (by omega) hN2 R Z te g (longBlock E Z te g k O) hover hRdy hO H hHist
    have hsc := hS' E hE hζE hT N (by omega) hN2 (longBlock E Z te g k O) rfl rfl rfl hRdy H hHist hcount hext
    have hcm' := hM' E hζE hT N (by omega) hN2 R Z te g (longBlock E Z te g k O) hover hRdy hO H hHist
    have hsplit := mac_absorb_bound (N : ℝ) hN1 (likelihoodScale N * sc xT N) _ _ (min cs cm / 2) cs cm hX
      hcpos (hNa N (by omega)) h2c1 h2c2 hcm' hsc
    rw [sub_add_cancel] at hsplit
    have hgoal : (N : ℝ) ^ (-(min cs cm / 2)) * (likelihoodScale N * powScale (-160558) N) =
        (N : ℝ) ^ (-(min cs cm / 2)) * (likelihoodScale N * sc xT N) := by rw [hpow]
    rw [hgoal]
    exact hsplit
  · have hempty : (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / longN T N = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl heq
      have hlt := mac_nsteps_empty T N te hTpos hN2 l (Finset.mem_range.mp hl)
      rw [heq] at hlt
      exact hg hlt
    show |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / longN T N = g), R.scoreWork E Z te l| ≤
      (N : ℝ) ^ (-(min cs cm / 2)) * (likelihoodScale N * powScale (-160558) N)
    rw [hempty, Finset.sum_empty, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hN0.le _) (mul_nonneg hL.le hpS.le)

end ChaosF.Proofs
