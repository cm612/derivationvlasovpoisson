module

public import CoulombCutoff.Long.S5Paths.LowMid
public import CoulombCutoff.Long.S5Paths.SlowPartnersAux
public import CoulombCutoff.Long.S5Paths.SlowPartnersGlobal
public import CoulombCutoff.Long.S5Paths.SlowPartnersLocal

/-!
# rev3 §5.4: slow encounters of a possible partner (node B.5.9)

Realises L1752-1804.  To prove `eq:partner` bound the absolute impulse of `G/N` received by `j`
during `J`.  First exclude possible partners `j` having a very slow encounter, i.e. some `k ≠ j` with
`d(z_j, z_k) ≤ C S`, `min_J |x_s(z_j) - x_s(z_k)| ≤ C H η`, `S = η L^{θ+δ}`: condition on `z_i`
and apply Lemma `forest` (B.2.5); by `eq:pathtube` the probability of `eq:possible` and the
conditional probability of a very slow encounter are `A = C H³ U min(U³,1) η²`,
`π = C H³ S⁴ η²`; `Nπ ≲ L^{-7}` and `N²Aπ/ℳ = o(1)` (numerology, B.5.12): at most `ℳ` possible
partners are lost.  Set `V = H⁻¹ L^{-(14.19+θ)/3}`.  For the remaining `j` the impulse at speeds below
`V` is bounded by the row sum of the symmetric kernel
`B(z,z') = N⁻¹ ∫_J 1_{Hη ≤ b, |Y_s| ≤ Cb}/(Hη + |Y_s|)² ds + η² 1_{d(z,z') ≤ CV, min_J|Y_s| ≤ CHη}/max(S, d(z,z'))`,
`Y_s = x_s(z) - x_s(z')`, with `N sup_z ∫ B dμ ≲ Hb + N H³ η⁴ V³`, `‖B‖_∞ ≲ (N H η²)⁻¹ + η²/S`,
both `O(L^{-δ} ξ)`; Lemma `delete` (threshold `L^{δ/4}`, B.2.7) gives impulse below `V` of `o(ξ)`
outside `O(ℳ)` labels.

Lean form: `slow_partners_excluded` (probabilistic, `PathProb`), `slowKernel` with
`slow_kernel_bounds` (deterministic, `PathDet`, for the reference law at the start `a`), and
`impulse_below_V` (probabilistic: outside `O(ℳ)` labels the impulse of `G/N` received by `j` at
relative speeds `< V` during `J` is `≤ C_c L^{-δ/4} ξ`, `o(ξ)` read as an explicit power gain).
Differs from the paper: `o(ξ)` is `≤ C_c L^{-δ/4} ξ`; the indicator `1_{Hη ≤ b}` is printed inside
the time integral and kept there; `C` of the kernel is the comparison constant `C_c`; `T`, `a ≤ ts`
are made explicit (the start is reached before the stop).

Main declarations: `slowKernel`, `slowEvent`, `slow_partners_local`, `slow_partners_global` (leaves), `slow_partners_excluded`,
`slow_kernel_bounds`, `impulseEvent`, `impulse_below_V_det`, `impulse_below_V_marks`,
`slow_partners_half` (leaves), `impulse_below_V_fixed`, `impulse_below_V`.
The union over the `O(N²)` starts and `eq:transfer` are `initialLaw_scale_union`
(`SlowPartnersAux`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The symmetric kernel `B(z, z')` of rev3 L1773-1780 (B.5.9), with comparison constant `Cc`,
speed cut `V`, scale `S`, interval `[0, LJ]` from the start `a`:
`N⁻¹ (∫_0^{L_J} 1_{Hη ≤ b, |Y_s| ≤ C b}/(Hη + |Y_s|)² ds) + η² 1_{…}/max(S, d(z,z'))`
(the time integral covers only the first term). -/
noncomputable def slowKernel (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (a LJ H V S b Cc : ℝ)
    (z z' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * (∫ s in (0 : ℝ)..LJ,
      (if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b then
        (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0)) +
    etaScale β N ^ 2 *
      (if phaseDist z z' ≤ Cc * V ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * etaScale β N then
        1 / max S (phaseDist z z') else 0)

/-- **Very slow partners** (rev3 L1752-1771; B.5.9): at most `C_c ℳ` possible partners have a very
slow encounter. -/
def SlowPartnersStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      Cc * (rangeOf pd.β).Mcal N H U <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j => ∃ k, k ≠ j ∧
          phaseDist (pd.Φ a Z₀ j) (pd.Φ a Z₀ k) ≤ Cc * (rangeOf pd.β).Sslow pd.β N H U ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)‖ ≤
              Cc * H * etaScale pd.β N)).card : ℝ)

/-- The event of `SlowPartnersStatement` at a fixed scale, with the marks `Z₀` of the start: more
than `C_c ℳ` possible partners of `i` have a very slow encounter (rev3 L1752-1771). -/
def slowEvent {N : ℕ} (pd : PathData N) (Cc U H a LJ : ℝ) (Z₀ : Config N) (i : Fin N) : Prop :=
  Cc * (rangeOf pd.β).Mcal N H U <
    (((pd.partners Z₀ Cc U H a LJ i).filter (fun j => ∃ k, k ≠ j ∧
      phaseDist (pd.Φ a Z₀ j) (pd.Φ a Z₀ k) ≤ Cc * (rangeOf pd.β).Sslow pd.β N H U ∧
      ∃ s ∈ Set.Icc (0 : ℝ) LJ,
        ‖refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)‖ ≤
          Cc * H * etaScale pd.β N)).card : ℝ)

/-- The global scales of `IsPathScale` (first disjunct): `H = 1`, `a = 0`, `L_J = T`,
`U = L^{-eSlow} 2^k ≤ R`. -/
def IsGlobalPathScale (r : PathRange) (N : ℕ) (T U H a LJ : ℝ) : Prop :=
  H = 1 ∧ a = 0 ∧ LJ = T ∧ (∃ k : ℕ, U = lScale N ^ (-r.eSlow) * 2 ^ k) ∧ U ≤ r.Rsc N

/-- The local scales of `IsPathScale` (second disjunct), see rev3 L1672-1686. -/
def IsLocalPathScale (r : PathRange) (N : ℕ) (T Δ U H a LJ : ℝ) : Prop :=
  (∃ k : ℕ, U = r.Rsc N * 2 ^ k) ∧ U ≤ (N : ℝ) ^ 2 ∧ H = r.Rsc N / min U 1 ∧
    (∃ q p : ℕ, a = q * Δ + p * H ∧ (p : ℝ) * H < Δ ∧ a + LJ ≤ (q + 1) * Δ) ∧
    0 ≤ LJ ∧ LJ ≤ H ∧ a + LJ ≤ T

/-- `IsPathScale` is the disjunction of the global and the local scales. -/
theorem isPathScale_iff (r : PathRange) (N : ℕ) (T Δ U H a LJ : ℝ) :
    IsPathScale r N T Δ U H a LJ ↔
      IsGlobalPathScale r N T U H a LJ ∨ IsLocalPathScale r N T Δ U H a LJ :=
  Iff.rfl

/-- **Very slow partners at a fixed local start, product law** (rev3 L1752-1771; B.5.9): for the
marks `Z` of the product law `μ_a^{⊗N}` at the start `a ∈ [0, T]` (`Φ = id`, so that `Φ_a Z = Z`),
with probability `≤ C N^{-D} e^{-B p}` no LOCAL scale with start `(U, H, a)` has a label `i` with
more than `C_c ℳ` possible partners having a very slow encounter.

Informal proof (risk M): condition on `z_i` and apply Lemma `forest` (B.2.5) to the possible
partners `j` of `i`: by `eq:pathtube` the probability of `eq:possible` is `A = C H³ U min(U³,1) η²`
and the conditional probability that `j` has a very slow encounter `d(z_j, z_k) ≤ C S`,
`min_J |x_s(z_j) - x_s(z_k)| ≤ C H η` is `π = C H³ S⁴ η²` (again `eq:pathtube`, `W = S`,
`l = Hη`); `Nπ ≲ L^{-7}` and `N² A π/ℳ = o(1)` (numerology of B.5.12) so that the forest estimate
gives the budget `C_c ℳ` outside probability `e^{-c ℳ}`.  At local scales `ℳ = 𝒫 max(U,1) ≥ 𝒫`
dominates `p = L^{a}`, `a ≤ 5.0052 < 5.008`, so `e^{-cℳ} ≤ C N^{-D} e^{-B p}`: this absorbs the
transfer cost `e^{B p}` of `eq:transfer`.  Paper: L1748-1750, L1752-1771.  The union over the
`O(N²)` starts and `eq:transfer` are done in `slow_partners_excluded`. -/
def SlowPartnersLocalStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Δ Cc D : ℝ, 0 < B → 0 < Δ → 1 ≤ Cc → 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ U H a : ℝ, a ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
        {Z | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ ∃ i : Fin N,
          slowEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ,
            fun _ Z => Z⟩ : PathData N) Cc U H a LJ Z i} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)))

/-- rev3 L1752-1771 (B.5.9), leaf for the local scales; see `SlowPartnersLocalStatement`
(risk M). -/
theorem slow_partners_local : SlowPartnersLocalStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Δ Cc D hB hΔ hCc hD
  obtain ⟨c', hc', N₂, hprob⟩ := slow_local_prob hP hCc
  obtain ⟨N₄, harith⟩ := slow_local_arith (c' := c') (B := B) (D := D) (Cc := Cc) hc' hCc hB hD
  set N₅ : ℕ := max (max N₂ N₄) 2 with hN₅
  refine ⟨1 + ∑ n ∈ Finset.range N₅, (n : ℝ) ^ D * Real.exp (B * pLong β κ n), ?_⟩
  intro f φ N Kε hS U H a ha
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have := vlasovMeasure_ref_isProb hP hS ha
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a with hμ
  set C : ℝ := 1 + ∑ n ∈ Finset.range N₅, (n : ℝ) ^ D * Real.exp (B * pLong β κ n) with hC
  have hC1 : 1 ≤ C := by
    have : 0 ≤ ∑ n ∈ Finset.range N₅, (n : ℝ) ^ D * Real.exp (B * pLong β κ n) :=
      Finset.sum_nonneg fun n _ => by positivity
    linarith
  have hpos : 0 < (N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)) := by positivity
  by_cases hsmall : N < N₅
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D * Real.exp (B * pLong β κ N) ≤
        ∑ n ∈ Finset.range N₅, (n : ℝ) ^ D * Real.exp (B * pLong β κ n) :=
      Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) ^ D * Real.exp (B * pLong β κ n))
        (fun n _ => by positivity) (Finset.mem_range.2 hsmall)
    have h2 : (N : ℝ) ^ D * Real.exp (B * pLong β κ N) *
        ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) = 1 := by
      rw [Real.rpow_neg hN0.le, Real.exp_neg]
      field_simp
    calc (1 : ℝ) = (N : ℝ) ^ D * Real.exp (B * pLong β κ N) *
          ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) := h2.symm
      _ ≤ C * ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ = C * (N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)) := by ring
  · push Not at hsmall
    have hN₂ : N₂ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hsmall
    have hN₄ : N₄ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hsmall
    by_cases hex : ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ
    swap
    · have : {Z : Fin N → Phase | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧
          ∃ i : Fin N, slowEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ,
            fun _ Z => Z⟩ : PathData N) Cc U H a LJ Z i} = ∅ := by
        ext Z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨LJ, hl, -⟩
        exact hex ⟨LJ, hl⟩
      rw [this, measure_empty]; exact bot_le
    obtain ⟨LJ₀, hl⟩ := hex
    obtain ⟨-, -, hHdef, -, h0, hLH, hLT⟩ := id hl
    have hU0 : 0 < U := by
      obtain ⟨⟨k, hk⟩, -⟩ := hl
      rw [hk]
      have : 0 < (rangeOf β).Rsc N := Real.rpow_pos_of_pos (by
        have := one_lt_lScale hN2; linarith) _
      positivity
    set LJ' : ℝ := min H (T - a) with hLJ'
    have hLJ'0 : 0 ≤ LJ' := le_min (h0.trans hLH) (by linarith)
    have hLJ'H : LJ' ≤ H := min_le_left _ _
    have hLJ'T : a + LJ' ≤ T := by have := min_le_right H (T - a); linarith
    have hM4 := Mcal_ge_four (β := β) hN2 (Or.inr hl)
    have hPM := Pcal_le_Mcal_local (β := β) hN2 hU0 hHdef
    have hpP := pLong_le_Pcal hP.β_mem hP.κ_mem hN2
    set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ,
      fun _ Z => Z⟩ with hpd
    set E : Fin N → Set (Config N) := fun i => {Z | Cc * (rangeOf β).Mcal N H U <
      ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
        slowPossLoc φ β N Cc U H a LJ' (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
          slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ' (Z j) (Z k))).card : ℝ)}
      with hE
    have hsub : {Z : Fin N → Phase | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧
        ∃ i : Fin N, slowEvent pd Cc U H a LJ Z i} ⊆ ⋃ i : Fin N, E i := by
      rintro Z ⟨LJ, hlj, i, hi⟩
      obtain ⟨-, -, -, -, h0', hLH', hLT'⟩ := hlj
      have hLJle : LJ ≤ LJ' := le_min hLH' (by linarith)
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      refine lt_of_lt_of_le hi ?_
      rw [Nat.cast_le]
      refine Finset.card_le_card ?_
      intro j hj
      simp only [PathData.partners, PathData.IsPossiblePartner, Finset.mem_filter,
        Finset.mem_univ, true_and, hpd] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [slowPossLoc, slowRelLoc]
      obtain ⟨⟨hji, h1, h2, s₀, hs₀, hss₀⟩, k, hkj, hd, s₁, hs₁, hss₁⟩ := hj
      exact ⟨hji, ⟨h1, h2, s₀, ⟨hs₀.1, hs₀.2.trans hLJle⟩, hss₀⟩, k, hkj, hd, s₁,
        ⟨hs₁.1, hs₁.2.trans hLJle⟩, hss₁⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hterm : ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ) (E i) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)) / N) := by
      intro i
      refine (hprob f φ N Kε hS hN₂ Δ U H a LJ₀ (Or.inr hl) ha LJ' hLJ'0 hLJ'H hLJ'T i).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have := harith N hN₄ ((rangeOf β).Mcal N H U) (pLong β κ N) ((rangeOf β).Mcal N H U) hM4
        (hpP.trans hPM) le_rfl
      rw [le_div_iff₀ hN0]
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hterm i)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hN0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_cancel₀ _ hN0.ne']
    calc (N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))
        = 1 * ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) := (one_mul _).symm
      _ ≤ C * ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) :=
          mul_le_mul_of_nonneg_right hC1 hpos.le
      _ = C * (N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)) := by ring

/-- **Very slow partners at the global scales, initial law** (rev3 L1748-1750, L1752-1771; B.5.9):
at the global scales (`H = 1`, `a = 0`, `L_J = T`) the marks `Φ_0(Z₀) = Z₀` are i.i.d. under
`initialLaw`, so no transfer is needed and probability `≤ C N^{-D}` suffices.

Informal proof (risk M): as for `slow_partners_local` (`eq:pathtube`, Lemma `forest` B.2.5 with
`Φ_0 = id`, product law `f_in^{⊗N}` directly), without `e^{-Bp}`: the forest budget `C_c ℳ` with
`ℳ ≳ L^{4.54}` gives `e^{-cℳ} ≤ C N^{-D}`; the numerology `N π ≲ L^{-7}`,
`N² A π/ℳ = o(1)` of B.5.12 is the same. -/
def SlowPartnersGlobalStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cc D : ℝ, 1 ≤ Cc → 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ U H a LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧
          ∃ i : Fin N,
            slowEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
              PathData N) Cc U H a LJ Z₀ i} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- At a global scale `U = L^{-eSlow} 2^k ≤ R` the index satisfies `k < N` (as in
`mem_scaleFamily`). -/
theorem global_index_lt {r : PathRange} (hr : r = stdRange ∨ r = extRange) {N : ℕ} (hN : 2 ≤ N)
    {k : ℕ} (hUR : lScale N ^ (-r.eSlow) * 2 ^ k ≤ r.Rsc N) : k < N := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have hRS : r.eR + r.eSlow ≤ 1 := by rcases hr with rfl | rfl <;> norm_num [stdRange, extRange]
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hLN : lScale N ^ (1 : ℝ) ≤ N := by rw [hNL]; exact mono _ _ (by norm_num)
  have h2k : (2 : ℝ) ^ k ≤ N := by
    have h2 : (2 : ℝ) ^ k ≤ lScale N ^ r.eR * lScale N ^ r.eSlow := by
      have := mul_le_mul_of_nonneg_right hUR (Real.rpow_nonneg hL0.le r.eSlow)
      have e : lScale N ^ (-r.eSlow) * 2 ^ k * lScale N ^ r.eSlow = 2 ^ k := by
        rw [mul_comm, ← mul_assoc, ← Real.rpow_add hL0]; simp
      rwa [e] at this
    rw [← Real.rpow_add hL0] at h2
    exact h2.trans ((mono _ _ hRS).trans hLN)
  have : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : ((2 ^ k : ℕ) : ℝ) ≤ N := by push_cast; exact h2k
  have := (Nat.cast_le.1 h3)
  omega

/-- `ℳ ≥ L⁴` at a global scale (`z_* ≤ eSlow - zOff`, `eP - z_* ≥ 4`). -/
theorem global_Mcal_ge {β : ℝ} {N : ℕ} (hN : 2 ≤ N) {T U : ℝ} {k : ℕ}
    (hU : U = lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) (hUR : U ≤ (rangeOf β).Rsc N) :
    lScale N ^ (4 : ℝ) ≤ (rangeOf β).Mcal N 1 U := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hL : 1 < lScale N := one_lt_lScale hN
  obtain ⟨-, hU0, -, -, -, hz, -, -⟩ := scale_exponents (T := T) (Δ := 1) (a := 0) (LJ := T) hr hN
    (Or.inl ⟨rfl, rfl, rfl, ⟨k, hU⟩, hUR⟩ : IsPathScale (rangeOf β) N T 1 U 1 0 T)
  have hP : (4 : ℝ) ≤ (rangeOf β).eP - (rangeOf β).zStar N 1 U := by
    rcases hr with h | h <;> rw [h] at hz ⊢ <;> norm_num [stdRange, extRange] at hz ⊢ <;> linarith
  unfold PathRange.Mcal PathRange.Pcal
  rw [← Real.rpow_add (by linarith)]
  rw [show (rangeOf β).eP + -(rangeOf β).zStar N 1 U = (rangeOf β).eP - (rangeOf β).zStar N 1 U
    by ring]
  calc lScale N ^ (4 : ℝ) ≤ lScale N ^ ((rangeOf β).eP - (rangeOf β).zStar N 1 U) :=
        Real.rpow_le_rpow_of_exponent_le hL.le hP
    _ = lScale N ^ ((rangeOf β).eP - (rangeOf β).zStar N 1 U) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- rev3 L1748-1750, L1752-1771 (B.5.9), global scales.  Route: union bound over the `N` values of
`k` (`U = L^{-eSlow} 2^k`) and the `N` labels `i` of the fixed-label estimate: Lemma `forest` after
conditioning on `z_i` (`slow_iid_count`, leaf), with `eq:pathtube` and the numerology
(`slow_global_data`, leaf); `Φ_0 = id` and `ℳ ≥ L⁴` make `e^{-c C_c ℳ log N} ≤ N^{-D-2}`;
for the finitely many `N` below the threshold the bound is trivial. -/
theorem slow_partners_global : SlowPartnersGlobalStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cc D hCc hD
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨c₁, c₂, hc₁, hc₂, N₁, hB⟩ := slow_global_data hP hCc
  obtain ⟨c', hc', N₀, hA⟩ := slow_iid_count hc₁ hc₂
  -- large `N`: `L⁴` is large
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      max 2 ((D + 2) / c') ≤ lScale N ^ (4 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (4 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 2 ((D + 2) / c'))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 h2
    refine ⟨N₂, fun N hN => ?_⟩
    have := hN₂ N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : lScale N ^ (4 : ℝ) = (N : ℝ) ^ (4 / 42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0]; norm_num
    rw [e]; exact this
  set N₃ : ℕ := max (max N₀ N₁) (max N₂ 2) with hN₃
  refine ⟨(N₃ : ℝ) ^ D + 1, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  by_cases hsmall : N < N₃
  · -- trivial
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₃ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    have h2 : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le]
    rw [← div_eq_mul_inv, le_div_iff₀ h2]
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N₃) D]
  · push Not at hsmall
    have hN₀ : N₀ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hsmall
    have hN₁' : N₁ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hsmall
    have hN₂' : N₂ ≤ N := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hsmall
    set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
    set E : ℕ → Fin N → Set (Config N) := fun k i => {Z₀ | lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤
        (rangeOf β).Rsc N ∧ slowEvent pd Cc (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 0 T Z₀ i}
      with hE
    have hcover : {Z₀ | ∃ U H a LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧
        ∃ i : Fin N, slowEvent pd Cc U H a LJ Z₀ i} ⊆
        ⋃ k ∈ Finset.range N, ⋃ i ∈ (Finset.univ : Finset (Fin N)), E k i := by
      rintro Z₀ ⟨U, H, a, LJ, ⟨hH, ha, hLJ, ⟨k, hk⟩, hUR⟩, i, hi⟩
      subst hH ha hk
      rw [hLJ] at hi
      exact Set.mem_biUnion (Finset.mem_range.2 (global_index_lt hr hN2 hUR))
        (Set.mem_biUnion (Finset.mem_univ i) ⟨hUR, hi⟩)
    have hterm : ∀ k ∈ Finset.range N, ∀ i ∈ (Finset.univ : Finset (Fin N)),
        initialLaw fin N (E k i) ≤ ENNReal.ofReal ((N : ℝ) ^ (-(D + 2))) := by
      intro k _ i _
      by_cases hUR : lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N
      swap
      · have : E k i = ∅ := by
          ext Z₀; simp only [hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hUR h.1
        rw [this, measure_empty]; exact bot_le
      set U := lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k with hU
      obtain ⟨b, π, hb0, hπ0, hbm, hπm, h1, h2⟩ := hB f φ N Kε hS hN₁' U ⟨k, rfl⟩ hUR
      have hMge := global_Mcal_ge (β := β) (T := T) hN2 hU hUR
      have hN2' := hN₂ N hN₂'
      set u := Cc * (rangeOf β).Mcal N 1 U with hu
      have hMge2 : 2 ≤ lScale N ^ (4 : ℝ) := (le_max_left _ _).trans hN2'
      have hDu : D + 2 ≤ c' * u := by
        have h3 : (D + 2) / c' ≤ lScale N ^ (4 : ℝ) := (le_max_right _ _).trans hN2'
        rw [div_le_iff₀ hc'] at h3
        have : lScale N ^ (4 : ℝ) ≤ u := by
          rw [hu]; nlinarith [hMge, Real.rpow_nonneg (one_pos.le.trans (one_lt_lScale hN2).le) (4 : ℝ)]
        nlinarith
      have hu2 : 2 ≤ u := hMge2.trans (by nlinarith [hMge, Real.rpow_nonneg (one_pos.le.trans (one_lt_lScale hN2).le) (4 : ℝ)])
      obtain ⟨hmP, hmR⟩ := slow_global_measurable hS hω Cc U ((rangeOf β).Sslow β N 1 U) 1 T
      have hmain := hA N hN₀ (initialMeasure fin) (slowPoss φ β N Cc U 1 T)
        (slowRel φ β N Cc ((rangeOf β).Sslow β N 1 U) 1 T) hmP hmR
        (slowRel_symm φ β N Cc _ 1 T) b π u hb0 hπ0 hu2 hbm hπm h1 h2 i
      refine (measure_mono ?_).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro Z₀ ⟨-, hZ⟩
        have hcard : ((pd.partners Z₀ Cc U 1 0 T i).filter (fun j => ∃ k', k' ≠ j ∧
            phaseDist (pd.Φ 0 Z₀ j) (pd.Φ 0 Z₀ k') ≤ Cc * (rangeOf pd.β).Sslow pd.β N 1 U ∧
            ∃ s ∈ Set.Icc (0 : ℝ) T,
              ‖refPos pd.φ 0 s (pd.Φ 0 Z₀ j) - refPos pd.φ 0 s (pd.Φ 0 Z₀ k')‖ ≤
                Cc * 1 * etaScale pd.β N)) =
            (Finset.univ.filter (fun j : Fin N => j ≠ i ∧ slowPoss φ β N Cc U 1 T (Z₀ i) (Z₀ j) ∧
              ∃ k', k' ≠ j ∧ slowRel φ β N Cc ((rangeOf β).Sslow β N 1 U) 1 T (Z₀ j) (Z₀ k'))) := by
          ext j
          simp only [PathData.partners, PathData.IsPossiblePartner, Finset.mem_filter,
            Finset.mem_univ, true_and, hpd, hΦ.zero, slowPoss, slowRel, and_assoc]
        have hZ' := hZ
        unfold slowEvent at hZ'
        rw [hcard] at hZ'
        exact hZ'
      · have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        calc Real.exp (-(c' * u * Real.log N)) ≤ Real.exp (-((D + 2) * Real.log N)) := by
              apply Real.exp_le_exp.2
              nlinarith [mul_le_mul_of_nonneg_right hDu hlog]
          _ = (N : ℝ) ^ (-(D + 2)) := by
              rw [Real.rpow_def_of_pos hN0]; ring_nf
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k hk => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i hi => hterm k hk i hi)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpw : (N : ℝ) * N * (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) := by
      rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0, Real.rpow_neg hN0.le (2 : ℝ),
        Real.rpow_two]
      field_simp
    rw [hpw]
    have h0 : 0 ≤ (N : ℝ) ^ (-D) := by positivity
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N₃) D]

/-- rev3 L1752-1771 (B.5.9). Route: split by `IsPathScale`.  Local scales: `eq:pathtube`, Lemma
`forest` (B.2.5) at the fixed start (`slow_partners_local`), union over the `O(N²)` starts
(`scaleFamily`) and `eq:transfer` (`initialLaw_scale_union`), `λ(a) ≤ B p` up to the stop.  Global
scales: `slow_partners_global` under `initialLaw` directly (no transfer). -/
theorem slow_partners_excluded : SlowPartnersStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨C₁, hC₁⟩ := slow_partners_local ω T β c C₀ κ χ W n fin ϕ Cg hP B Δ Cc (D + 2) hB hΔ hCc
    (by linarith)
  obtain ⟨C₂, hC₂⟩ := slow_partners_global ω T β c C₀ κ χ W n fin ϕ Cg hP Cc D hCc hD
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * max C₁ 0 + max C₂ 0, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  set S : ℝ → ℝ → ℝ → Set (Config N) := fun U H a =>
    {Z | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ ∃ i : Fin N,
      slowEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ,
        fun _ Z => Z⟩ : PathData N) Cc U H a LJ Z i} with hSdef
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S
    (max C₁ 0 * (N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N)))
    (fun U H a _ ha => (hC₁ f φ N Kε hS U H a ha).trans (ENNReal.ofReal_le_ofReal (by
      gcongr; exact le_max_left _ _)))
  have hloc : initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        slowEvent pd Cc U H a LJ Z₀ i} ≤
      ENNReal.ofReal (K * max C₁ 0 * (N : ℝ) ^ (-D)) := by
    refine le_trans (measure_mono ?_) (hglue.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
      exact ⟨ts, hts, hbs, U, H, a, LJ, Or.inr hscale, hats, ⟨LJ, hscale, i, hi⟩⟩
    · have hcard := scaleFamily_card_le (rangeOf β) N T Δ
      have hcard' : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤ K * (N : ℝ) ^ 2 := by
        have h1 : (⌈Δ * N⌉₊ : ℝ) + 1 ≤ (Δ + 2) * N := by
          have := Nat.ceil_lt_add_one (show 0 ≤ Δ * (N : ℝ) by positivity)
          nlinarith
        have h2 : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤
            N + 3 * N * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) := by exact_mod_cast hcard
        refine h2.trans ?_
        have h3 : (N : ℝ) * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) ≤ N * (Q * ((Δ + 2) * N)) := by
          gcongr
        have h4 : (N : ℝ) ≤ N ^ 2 := by nlinarith
        nlinarith [mul_nonneg hN0.le hQ0]
      have hpw : (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹ := by
        rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
          Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
      have he := Real.exp_pos (B * pLong β κ N)
      have hee : Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N)) = 1 := by
        rw [← Real.exp_add]; simp
      calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (Real.exp (B * pLong β κ N) *
            (max C₁ 0 * (N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))))
          ≤ (K * (N : ℝ) ^ 2) * (Real.exp (B * pLong β κ N) *
            (max C₁ 0 * (N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N)))) := by
            gcongr
        _ = K * max C₁ 0 * (N : ℝ) ^ (-D) := by
            rw [hpw]
            have : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
            calc K * (N : ℝ) ^ 2 * (Real.exp (B * pLong β κ N) *
                  (max C₁ 0 * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹) * Real.exp (-(B * pLong β κ N))))
                = K * max C₁ 0 * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) *
                  (Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N))) := by ring
              _ = _ := by rw [this, hee]; ring
  have hglob : initialLaw fin N {Z₀ | ∃ U H a LJ : ℝ,
      IsGlobalPathScale (rangeOf β) N T U H a LJ ∧ ∃ i : Fin N, slowEvent pd Cc U H a LJ Z₀ i} ≤
      ENNReal.ofReal (max C₂ 0 * (N : ℝ) ^ (-D)) :=
    (hC₂ f φ N Kε hS Φ hΦ).trans (ENNReal.ofReal_le_ofReal (by
      gcongr; exact le_max_left _ _))
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  calc _ ≤ initialLaw fin N ({Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          slowEvent pd Cc U H a LJ Z₀ i} ∪
        {Z₀ | ∃ U H a LJ : ℝ,
          IsGlobalPathScale (rangeOf β) N T U H a LJ ∧ ∃ i : Fin N, slowEvent pd Cc U H a LJ Z₀ i}) := by
        refine measure_mono ?_
        rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
        rcases hscale with hg | hl
        · right
          exact ⟨U, H, a, LJ, hg, i, hi⟩
        · exact Or.inl ⟨ts, hts, hbs, U, H, a, LJ, hl, hats, i, hi⟩
    _ ≤ _ := (measure_union_le _ _).trans ((add_le_add hloc hglob).trans (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)))

/-- **The kernel `B`** (rev3 L1773-1790; B.5.9): `N sup_z ∫ B dμ ≲ H b + N H³ η⁴ V³` and
`‖B‖_∞ ≲ (N H η²)⁻¹ + η²/S`, `μ = g_a dz` the reference law at the start. -/
def SlowKernelBoundsStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    (∀ z : Phase, (N : ℝ) * ∫ z', slowKernel e.φ e.β N a LJ H (r.Vcut N H U) (r.Sslow e.β N H U)
        (r.bsc N) Cc z z' ∂(vlasovMeasure e.g a) ≤
      C * (H * r.bsc N + N * H ^ 3 * etaScale e.β N ^ 4 * r.Vcut N H U ^ 3)) ∧
    (∀ z z' : Phase, |slowKernel e.φ e.β N a LJ H (r.Vcut N H U) (r.Sslow e.β N H U)
        (r.bsc N) Cc z z'| ≤
      C * (((N : ℝ) * H * etaScale e.β N ^ 2)⁻¹ + etaScale e.β N ^ 2 / r.Sslow e.β N H U))

/-- rev3 L1782-1790 (B.5.9). Route: spatial integration and `eq:pathtube` on dyadic phase
distances. -/
theorem slow_kernel_bounds : SlowKernelBoundsStatement := by
  sorry

/-- **Impulse below speed `V`** (rev3 L1790-1798; B.5.9): outside `O(ℳ)` possible partners, the
absolute impulse of `G/N` (`G = χ(2|·|/b) K_ε`) received by `j` during `J` (up to the stop) from
third particles at relative speed `< V` is at most `C_c L^{-δ/4} ξ`. -/
def ImpulseBelowVStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      Cc * (rangeOf pd.β).Mcal N H U <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
          Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf pd.β).xi pd.β N H U <
            ∑ k ∈ Finset.univ.erase j,
              ∫ s in a..(min (a + LJ) ts),
                if ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖ < (rangeOf pd.β).Vcut N H U then
                  (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
                    farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N)
                      ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖ else 0)).card : ℝ)

/-- The event of `ImpulseBelowVStatement` at a fixed scale and stop `ts` (rev3 L1790-1798). -/
def impulseEvent {N : ℕ} (pd : PathData N) (Cc U H a LJ ts : ℝ) (Z₀ : Config N) (i : Fin N) :
    Prop :=
  Cc * (rangeOf pd.β).Mcal N H U <
    (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
      Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf pd.β).xi pd.β N H U <
        ∑ k ∈ Finset.univ.erase j,
          ∫ s in a..(min (a + LJ) ts),
            if ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖ < (rangeOf pd.β).Vcut N H U then
              (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
                farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N)
                  ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖ else 0)).card : ℝ)

/-- **Impulse below speed `V` at a fixed start** (rev3 L1790-1798; B.5.9), the content of
`ImpulseBelowVStatement` for the scales with a given start `(U, H, a)`: up to the stops, outside
`C_c ℳ` possible partners the impulse of `G/N` at relative speeds `< V` is `≤ C_c L^{-δ/4} ξ`, with
`initialLaw`-measure of the exceptional set `≤ C N^{-D}`.

Informal proof (risk H): exclude the possible partners with a very slow encounter
(`slow_partners_excluded`); for the others, up to the individual stop (where `|e_j|, |ė_j|` are
controlled, `eq:gronwall` of B.5.11), the impulse at speeds below `V` is bounded by the row sum of
the symmetric kernel `B` (`slowKernel`) at the marks `Φ_a(Z₀)`; `slow_kernel_bounds` gives
`N sup ∫ B dμ ≲ H b + N H³ η⁴ V³` and `‖B‖_∞ ≲ (N H η²)⁻¹ + η²/S`, both `O(L^{-δ} ξ)`; Lemma
`delete` (threshold `L^{δ/4}`, B.2.7) at the fixed start with `eq:transfer` (`λ(a) ≤ B p`) gives
the impulse `o(ξ)` outside `O(ℳ)` labels. -/
def ImpulseBelowVFixedStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ U H a : ℝ,
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧
          ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            impulseEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
              PathData N) Cc U H a LJ ts Z₀ i} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- `j` has a *very slow encounter* at the start `a` (rev3 L1752-1756; the filter of `slowEvent`):
some `k ≠ j` with `d(z_j, z_k) ≤ C_c S` and `min_J |x_s(z_j) - x_s(z_k)| ≤ C_c H η`. -/
def PathData.VerySlow {N : ℕ} (pd : PathData N) (Z₀ : Config N) (Cc U H a LJ : ℝ) (j : Fin N) :
    Prop :=
  ∃ k, k ≠ j ∧
    phaseDist (pd.Φ a Z₀ j) (pd.Φ a Z₀ k) ≤ Cc * (rangeOf pd.β).Sslow pd.β N H U ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)‖ ≤ Cc * H * etaScale pd.β N

/-- The absolute impulse of `G/N` received by `j` on `[a, min(a + L_J, ts)]` from third particles
at relative speed `< V` (the sum in `impulseEvent`, rev3 L1790-1798). -/
noncomputable def PathData.impulseBelowV {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (U H a LJ ts : ℝ) (j : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase j,
    ∫ s in a..(min (a + LJ) ts),
      if ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖ < (rangeOf pd.β).Vcut N H U then
        (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
          farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N)
            ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖ else 0

/-- Row sum `∑_{k ≠ j} B(z_j, z_k)` of the kernel `slowKernel` (comparison constant `Ck`) at the
marks `Z` (rev3 L1773-1780). -/
noncomputable def slowRowSum (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (a LJ H U Ck : ℝ)
    (Z : Config N) (j : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, slowKernel φ β N a LJ H ((rangeOf β).Vcut N H U)
    ((rangeOf β).Sslow β N H U) ((rangeOf β).bsc N) Ck (Z j) (Z k)

/-- **Domination by the kernel `B`** (rev3 L1776-1786; B.5.9; deterministic leaf, risk H): there
are a kernel constant `C_k ≥ 1` and `C_dom > 0` such that up to the stop, for every possible
partner `j` of `i` without a very slow encounter, the impulse below `V` is at most `C_dom` times the
row sum of `slowKernel` (constant `C_k`) at the marks `Φ_a(Z₀)`.

Informal proof: up to the stop, `|ė_j| ≲ η` (`BeforeStop`: `d(Z_j, Z̄_j) ≤ C_s η`, and the
reference flow is Lipschitz in the mark on `[0, T]`), so `|e_j(s)| ≲ η s ≲ H η` on `J`
(`L_J ≤ H`, or `H = 1`, `L_J = T` globally).  On the support `|x| ≤ b` of `G = K_ε - K_far`,
`|G(x)| ≲ (ε + |x|)⁻²` (`IsCutoffKernel`, `farKernelLong`).  Actual distances `≥ C' H η`:
`|Y_s| ≤ |x| + O(Hη) ≤ C_k b` and `(ε + |x|)⁻² ≲ (Hη + |Y_s|)⁻²`, the first term of `B` (time
integral, `1_{Hη ≤ b}` as there is nothing to bound if `Hη > b`).  Actual distances `< C' H η`:
no very slow encounter gives `d(z_j, z_k) ≥ C_c S ≫ H η`, the relative speed at contact is
comparable to `d(z_j, z_k)` (reference flow over `J`), `< V` gives `d(z_j, z_k) ≤ C_k V`, and
contacts are sustained approaches (`contact_speed_stable`), so `impulse_of_speed` bounds the impulse
of the `O(1)` contacts of the pair by `C η²/max(S, d)`, the second term of `B`. -/
def ImpulseBelowVDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → ∃ Ck Cdom : ℝ, 1 ≤ Ck ∧ 0 < Cdom ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ U H a LJ ts : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ts ≤ T →
    ∀ Z₀ : Config N,
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
        B Cs ts Z₀ →
    ∀ i j : Fin N,
      j ∈ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
        Z₀ Cc U H a LJ i →
      ¬ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).VerySlow
        Z₀ Cc U H a LJ j →
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).impulseBelowV
          Z₀ U H a LJ ts j ≤
        Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j

/-- rev3 L1776-1786 (B.5.9), deterministic leaf; see `ImpulseBelowVDetStatement` (risk H). -/
theorem impulse_below_V_det : ImpulseBelowVDetStatement := by
  sorry

/-- **Large kernel row sums are rare** (rev3 L1786-1803; B.5.9; probabilistic leaf, risk M):
for any kernel constant `C_k ≥ 1` and `C_dom > 0`, up to the stop, at a fixed start `(U, H, a)`, more
than `C_c ℳ/2` possible partners `j` of some `i` with `C_dom ∑_{k ≠ j} B(z_j, z_k) > C_c L^{-δ/4} ξ`
(marks `z = Φ_a(Z₀)`) occur with `initialLaw`-measure `≤ C N^{-D}`.

Informal proof: by `eq:transfer` (`transfer_g`, `λ(a) ≤ B p` up to the stop) pass to the product
of the reference law `μ = g_a dz` at the cost `e^{B p}`.  `slow_kernel_bounds` (constant `C_k`)
gives `N sup ∫ B dμ ≲ H b + N H³ η⁴ V³` and `‖B‖_∞ ≲ (N H η²)⁻¹ + η²/S`, both `O(L^{-δ} ξ)`
(numerology B.5.12), so `H' = C_dom L^{δ/2} B/(C_c ξ)` satisfies `0 ≤ H' ≤ 1` and
`N sup ∫ H' dμ ≲ L^{-δ/2}` for `N ≥ N₀`; `H'` is symmetric and measurable.  Lemma `delete`
(symmetric, `delete_lemma_symmetric`, `θ = δ/168` so that `N^θ = L^{δ/4}`, `P_* = C_c ℳ/(2 C)`,
`ℳ ≥ L^{4.5} ≥ N^θ`) leaves every retained centre with full row sum `≤ L^{δ/4}`, i.e.
`C_dom ∑_k B ≤ C_c L^{-δ/4} ξ`, outside `C_c ℳ/2` labels, except on probability
`e^{-c P_* log N} ≤ C N^{-D} e^{-B p}` (`ℳ log N ≫ p`; small `N` absorbed in `C`). -/
def ImpulseBelowVMarksStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc Ck Cdom D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → 1 ≤ Ck → 0 < Cdom → 0 < D →
  ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ U H a : ℝ,
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧
          ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            Cc / 2 * (rangeOf β).Mcal N H U <
              ((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
                  PathData N).partners Z₀ Cc U H a LJ i).filter (fun j =>
                Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
                  Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1786-1803 (B.5.9), probabilistic leaf; see `ImpulseBelowVMarksStatement` (risk M). -/
theorem impulse_below_V_marks : ImpulseBelowVMarksStatement := by
  sorry

/-- **Very slow partners, half budget** (rev3 L1752-1771; B.5.9; probabilistic leaf, risk M): as
`SlowPartnersStatement` with the budget `C_c ℳ/2` instead of `C_c ℳ` (the printed budget is
`O(ℳ)`; the comparison constants stay `C_c`).

Informal proof: the proof of `slow_partners_excluded` (`slow_partners_local`, `slow_partners_global`,
Lemma `forest` with `P_*` replaced by `P_*/2`, union over the starts, `eq:transfer`); the forest
bound `e^{-c ℳ}` only changes `c`. -/
def SlowPartnersHalfStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      Cc / 2 * (rangeOf pd.β).Mcal N H U <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)

/-- rev3 L1752-1771 (B.5.9), probabilistic leaf; see `SlowPartnersHalfStatement` (risk M). -/
theorem slow_partners_half : SlowPartnersHalfStatement := by
  sorry

/-- rev3 L1790-1798 (B.5.9); see `ImpulseBelowVFixedStatement`.  Route: a bad possible partner
either has a very slow encounter (`slow_partners_half`, budget `C_c ℳ/2`) or, by the deterministic
domination `impulse_below_V_det`, a kernel row sum `> C_c L^{-δ/4} ξ / C_dom`
(`impulse_below_V_marks`, budget `C_c ℳ/2`); union bound. -/
theorem impulse_below_V_fixed : ImpulseBelowVFixedStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨Ck, Cdom, hCk, hCdom, hdet⟩ := impulse_below_V_det ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc
    hB hCs hΔ hCc
  obtain ⟨C₂, hC₂⟩ := impulse_below_V_marks ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Ck Cdom D hB
    hCs hΔ hCc hCk hCdom hD
  obtain ⟨C₃, hC₃⟩ := slow_partners_half ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  refine ⟨max C₂ 0 + max C₃ 0, ?_⟩
  intro f φ N Kε hS Φ hΦ U H a
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  have hsub : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        impulseEvent pd Cc U H a LJ ts Z₀ i} ⊆
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            Cc / 2 * (rangeOf β).Mcal N H U <
              (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
                Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
                  Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)} ∪
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            Cc / 2 * (rangeOf β).Mcal N H U <
              (((pd.partners Z₀ Cc U H a LJ i).filter
                (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)} := by
    rintro Z₀ ⟨ts, hts, hbs, LJ, hscale, hats, i, hi⟩
    set P := pd.partners Z₀ Cc U H a LJ i with hPdef
    set Bad := P.filter (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
      pd.impulseBelowV Z₀ U H a LJ ts j) with hBad
    set VS := P.filter (fun j => pd.VerySlow Z₀ Cc U H a LJ j) with hVS
    set KL := P.filter (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
      Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j) with hKL
    have hBadsub : Bad ⊆ VS ∪ KL := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases Classical.em (pd.VerySlow Z₀ Cc U H a LJ j) with hvs | hvs
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj.1, hvs⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj.1, ?_⟩)
        exact hj.2.trans_le (hdet f φ N Kε hS Φ hΦ U H a LJ ts hscale hats hts.2 Z₀ hbs i j hj.1 hvs)
    have hcard : (Bad.card : ℝ) ≤ VS.card + KL.card := by
      exact_mod_cast (Finset.card_le_card hBadsub).trans (Finset.card_union_le _ _)
    have hi' : Cc * (rangeOf β).Mcal N H U < (Bad.card : ℝ) := hi
    by_cases hv : Cc / 2 * (rangeOf β).Mcal N H U < (VS.card : ℝ)
    · exact Or.inr ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hv⟩
    · refine Or.inl ⟨ts, hts, hbs, LJ, hscale, hats, i, ?_⟩
      show Cc / 2 * (rangeOf β).Mcal N H U < (KL.card : ℝ)
      linarith
  refine le_trans (measure_mono hsub) ((measure_union_le _ _).trans ?_)
  have h2 := hC₂ f φ N Kε hS Φ hΦ U H a
  have h3 := hC₃ f φ N Kε hS Φ hΦ
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  refine (add_le_add h2 h3).trans ?_
  calc ENNReal.ofReal (C₂ * (N : ℝ) ^ (-D)) + ENNReal.ofReal (C₃ * (N : ℝ) ^ (-D))
      ≤ ENNReal.ofReal (max C₂ 0 * (N : ℝ) ^ (-D)) +
          ENNReal.ofReal (max C₃ 0 * (N : ℝ) ^ (-D)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))
    _ = ENNReal.ofReal ((max C₂ 0 + max C₃ 0) * (N : ℝ) ^ (-D)) := by
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hpos)
          (mul_nonneg (le_max_right _ _) hpos)]

/-- rev3 L1790-1798 (B.5.9). Route: union bound over the `O(N²)` starts (`scaleFamily`) of
`impulse_below_V_fixed`; the row sums of `slowKernel` and Lemma `delete` (B.2.7) are in the leaf. -/
theorem impulse_below_V : ImpulseBelowVStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨C₁, hC₁⟩ := impulse_below_V_fixed ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc (D + 2) hB hCs
    hΔ hCc (by linarith)
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * max C₁ 0, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  set Ev : ℝ × ℝ × ℝ → Set (Config N) := fun x =>
    {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ x.1 x.2.1 x.2.2 LJ ∧ x.2.2 ≤ ts ∧ ∃ i : Fin N,
        impulseEvent pd Cc x.1 x.2.1 x.2.2 LJ ts Z₀ i} with hEv
  have hsub : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        impulseEvent pd Cc U H a LJ ts Z₀ i} ⊆ ⋃ x ∈ scaleFamily (rangeOf β) N T Δ, Ev x := by
    rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
    exact Set.mem_iUnion₂.2 ⟨(U, H, a), mem_scaleFamily hr hN2 hΔ hscale (hats.trans hts.2),
      ts, hts, hbs, LJ, hscale, hats, i, hi⟩
  refine le_trans (measure_mono hsub) ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ x ∈ scaleFamily (rangeOf β) N T Δ,
      initialLaw fin N (Ev x) ≤ ENNReal.ofReal (max C₁ 0 * (N : ℝ) ^ (-(D + 2))) :=
    fun x _ => (hC₁ f φ N Kε hS Φ hΦ x.1 x.2.1 x.2.2).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard := scaleFamily_card_le (rangeOf β) N T Δ
  have hcard' : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤ K * (N : ℝ) ^ 2 := by
    have h1 : (⌈Δ * N⌉₊ : ℝ) + 1 ≤ (Δ + 2) * N := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Δ * (N : ℝ) by positivity)
      nlinarith
    have h2 : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤
        N + 3 * N * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) := by exact_mod_cast hcard
    refine h2.trans ?_
    have h3 : (N : ℝ) * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) ≤ N * (Q * ((Δ + 2) * N)) := by
      gcongr
    have h4 : (N : ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith [mul_nonneg hN0.le hQ0]
  have hpw : (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹ := by
    rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0, Real.rpow_neg hN0.le (2 : ℝ),
      Real.rpow_two]
  calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (max C₁ 0 * (N : ℝ) ^ (-(D + 2)))
      ≤ (K * (N : ℝ) ^ 2) * (max C₁ 0 * (N : ℝ) ^ (-(D + 2))) := by gcongr
    _ = K * max C₁ 0 * (N : ℝ) ^ (-D) := by
        rw [hpw]
        have : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
        calc K * (N : ℝ) ^ 2 * (max C₁ 0 * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹))
            = K * max C₁ 0 * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) := by ring
          _ = _ := by rw [this]; ring

end CoulombCutoff
