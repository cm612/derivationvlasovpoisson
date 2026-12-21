module

public import CoulombCutoff.Long.S5Paths.LowMid
public import CoulombCutoff.Long.S5Paths.SlowKernelTailAux
public import CoulombCutoff.Long.S5Paths.SlowPartnersAux
public import CoulombCutoff.Long.S5Paths.SlowPartnersGlobal
public import CoulombCutoff.Long.S5Paths.SlowPartnersLocal
public import CoulombCutoff.Long.S5Paths.SlowPartnersHalfAux
public import CoulombCutoff.Long.S5Paths.ImpulseMarksAux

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
`slow_kernel_bounds` (leaf), `impulseEvent`, `impulse_pair_dom` (leaf), `impulse_below_V_det`,
`slowKernel_mono_LJ`, `slowKernel_measurable`, `impulse_below_V_marks`,
`slow_partners_half`, `impulse_below_V_fixed`, `impulse_below_V`.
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

/-- **Domination by the kernel `B`** (rev3 L1776-1786; B.5.9; deterministic): there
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

/-- The impulse of `G/N` received by `j` from the single particle `k` on `[a, min(a + L_J, ts)]`
at relative speed `< V` (one summand of `PathData.impulseBelowV`). -/
noncomputable def PathData.pairImpulseBelowV {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (U H a LJ ts : ℝ) (j k : Fin N) : ℝ :=
  ∫ s in a..(min (a + LJ) ts),
    if ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖ < (rangeOf pd.β).Vcut N H U then
      (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
        farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N)
          ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖ else 0

/-- `impulseBelowV` is the sum over `k ≠ j` of the pair impulses `pairImpulseBelowV`. -/
theorem PathData.impulseBelowV_eq_sum {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (U H a LJ ts : ℝ) (j : Fin N) :
    pd.impulseBelowV Z₀ U H a LJ ts j =
      ∑ k ∈ Finset.univ.erase j, pd.pairImpulseBelowV Z₀ U H a LJ ts j k := rfl

/-- **Domination of one pair impulse by the kernel** (rev3 L1776-1786; B.5.9; deterministic leaf,
risk H): the per-pair form of `ImpulseBelowVDetStatement`, for every `k ≠ j`
`∫_J 1_{|v_j - v_k| < V} N⁻¹ |G(x_j - x_k)| ≤ C_dom B(z_j, z_k)`, `B = slowKernel` with constant
`C_k` at the marks `z = Φ_a(Z₀)`, `G = K_ε - K_far = χ(2|·|/b) K_ε`.

Informal proof (rev3 L1776-1786).  (1) Errors: up to the stop `d(Z_j(t), φ_{t,0} Z_j(0)) ≤ C_s η`
(`BeforeStop`) and the reference flow is `Lip`-Lipschitz on `[0, T]` (`hasLip`, composition
`φ_{t,a} ∘ φ_{a,0} = φ_{t,0}`), so `|e_j(s)| ≤ C_e η`, `C_e = (1 + Lip) C_s`, on `J ∩ [a, ts]`
(as in `multAux_encounter_dist`).  (2) Kernel: `G(x) = 0` for `|x| ≥ b/2` (`χ` supported in
`[0, 1]`) and `|G(x)| ≤ |K_ε(x)| ≤ C |x|⁻²` (`IsCutoffKernel`).  (3) Far times
`|x_j - x_k| ≥ C' H η`: `|Y_{s-a}| ≤ |x| + 2 C_e η ≤ C_k b` and `Hη + |Y_{s-a}| ≤ C |x|`, so the
integrand is `≤ C N⁻¹ 1_{Hη ≤ b, |Y| ≤ C_k b} (Hη + |Y_{s-a}|)⁻²` (if `Hη > b` then
`|x| ≥ C'Hη > b/2` and `G = 0`); integrate over `s - a ∈ [0, L_J]`: the first term of `B`.
(4) Near times `|x_j - x_k| < C' H η`: then `min_J |Y| ≤ (C' + 2C_e) H η ≤ C_k H η` and, at such a
time with `|v_j - v_k| < V`, `d(z_j, z_k) ≤ 2 Lip (2 C_e η + C' H η + V) ≤ C_k V`; no very slow
encounter (`¬ VerySlow`, comparison constant `C_c`) gives `d(z_j, z_k) > C_c S`, the relative
speed at contact is `≳ d(z_j, z_k)`, contacts are sustained approaches (`contact_speed_stable`),
and `impulse_of_speed` bounds the impulse of the `O(1)` contacts by `C η²/max(S, d)`: the second
term of `B`.  Caveat (why risk H): step (4) needs the near zone `|Y| ≤ (C' + 2C_e) H η` to be
inside the very slow zone `|Y| ≤ C_c H η`, i.e. `C_c H ≥ C' + 2 C_e`; the paper takes the
comparison constant `C` large (depending on `C_s` and the data), while here `C_c ≥ 1` is arbitrary
and `H = 1` on the global scales.  If this fails, the statement has to be read with `C_c` large. -/
def ImpulsePairDomStatement : Prop :=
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
    ∀ k : Fin N, k ≠ j →
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
          PathData N).pairImpulseBelowV Z₀ U H a LJ ts j k ≤
        Cdom * slowKernel φ β N a LJ H ((rangeOf β).Vcut N H U) ((rangeOf β).Sslow β N H U)
          ((rangeOf β).bsc N) Ck (Φ a Z₀ j) (Φ a Z₀ k)

/-- rev3 L1776-1786 (B.5.9); see `ImpulsePairDomStatement` (deterministic leaf, risk H). -/
theorem impulse_pair_dom : ImpulsePairDomStatement := by
  sorry

/-- rev3 L1776-1786 (B.5.9); see `ImpulseBelowVDetStatement`: sum the per-pair domination
`impulse_pair_dom` over `k ≠ j`. -/
theorem impulse_below_V_det : ImpulseBelowVDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨Ck, Cdom, hCk, hCdom, hpair⟩ :=
    impulse_pair_dom ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  refine ⟨Ck, Cdom, hCk, hCdom, ?_⟩
  intro f φ N Kε hS Φ hΦ U H a LJ ts hs hats htsT Z₀ hstop i j hj hslow
  rw [PathData.impulseBelowV_eq_sum, slowRowSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    hpair f φ N Kε hS Φ hΦ U H a LJ ts hs hats htsT Z₀ hstop i j hj hslow k
      (Finset.ne_of_mem_erase hk)

/-- **Large kernel row sums are rare** (rev3 L1786-1803; B.5.9; probabilistic):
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

/-- `slowKernel` is symmetric (`|Y_s|` and `d(z, z')` are). -/
theorem slowKernel_symm (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (a LJ H V S b Cc : ℝ)
    (z z' : Phase) :
    slowKernel φ β N a LJ H V S b Cc z z' = slowKernel φ β N a LJ H V S b Cc z' z := by
  have h1 : phaseDist z z' = phaseDist z' z := by
    unfold phaseDist; rw [norm_sub_rev z.1, norm_sub_rev z.2]
  have h2 : ∀ s : ℝ, ‖refPos φ a s z - refPos φ a s z'‖ = ‖refPos φ a s z' - refPos φ a s z‖ :=
    fun s => norm_sub_rev _ _
  unfold slowKernel
  simp only [h1, h2]

/-- `slowKernel ≥ 0` for `L_J ≥ 0`, `H ≥ 0`. -/
theorem slowKernel_nonneg (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) {a LJ H : ℝ}
    (V S b Cc : ℝ) (hLJ : 0 ≤ LJ) (hH : 0 ≤ H) (z z' : Phase) :
    0 ≤ slowKernel φ β N a LJ H V S b Cc z z' := by
  have hη : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
  unfold slowKernel
  refine add_nonneg (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hLJ fun s _ => ?_))
    (mul_nonneg (by positivity) ?_)
  · split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  · split_ifs
    · have : 0 ≤ phaseDist z z' := by unfold phaseDist; positivity
      exact one_div_nonneg.2 (this.trans (le_max_right _ _))
    · exact le_rfl

/-- The integrand of the first term of `slowKernel` is measurable in `s` and bounded by
`(H η)^{-2}` (for `H η > 0`; the reference flow is jointly continuous). -/
theorem slowKernel_integrand_bound {ω T β c C₀ : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1) {a H : ℝ} (b Cc : ℝ)
    (hHη : 0 < H * etaScale β N) (z z' : Phase) :
    Measurable (fun s : ℝ => if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b
        then (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0) ∧
      ∀ s, 0 ≤ (if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b
        then (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0) ∧
      (if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b
        then (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0) ≤
        (H * etaScale β N) ^ (-(2 : ℝ)) := by
  have hc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  have hY : Continuous (fun s : ℝ => ‖refPos φ a s z - refPos φ a s z'‖) := by
    unfold refPos
    have h1 : Continuous (fun s : ℝ => φ (a + s) a z) :=
      hc.comp (by fun_prop : Continuous fun s : ℝ => (a + s, a, z))
    have h2 : Continuous (fun s : ℝ => φ (a + s) a z') :=
      hc.comp (by fun_prop : Continuous fun s : ℝ => (a + s, a, z'))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  refine ⟨Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_le hY.measurable measurable_const)) ?_ measurable_const, fun s => ?_⟩
  · exact ((continuous_const.add hY).rpow_const (fun s => Or.inl
      (add_pos_of_pos_of_nonneg hHη (norm_nonneg _)).ne')).measurable
  · split_ifs
    · exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_le_rpow_of_nonpos hHη
        (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)⟩
    · exact ⟨le_rfl, Real.rpow_nonneg hHη.le _⟩

/-- The uniform part of the kernel bound, for any window of length at most `K * H`. -/
theorem slowKernel_abs_le {ω T β c C₀ : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1)
    {a LJ H V S b Cc K : ℝ} (hH : 0 < H) (hslow : 0 < S)
    (hLJ : 0 ≤ LJ) (hwin : LJ ≤ K * H) (z z' : Phase) :
    |slowKernel φ β N a LJ H V S b Cc z z'| ≤
      K * (((N : ℝ) * H * etaScale β N ^ 2)⁻¹) + etaScale β N ^ 2 / S := by
  have hN0 : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) hS.two_le)
  have hη : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (mul_pos hN0 (Real.rpow_pos_of_pos hN0 _)) _
  have hHη := mul_pos hH hη
  obtain ⟨hm, hb⟩ := slowKernel_integrand_bound hS hω (a := a) b Cc hHη z z'
  rw [abs_of_nonneg (slowKernel_nonneg φ β N V S b Cc hLJ hH.le z z')]
  unfold slowKernel
  refine add_le_add ?_ ?_
  · have hi : IntervalIntegrable (fun s : ℝ =>
        if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b
        then (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0)
        volume 0 LJ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLJ]
      refine Integrable.mono' (g := fun _ => (H * etaScale β N) ^ (-(2 : ℝ)))
        (integrable_const _) hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun s => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (hb s).1]
      exact (hb s).2
    calc
      _ ≤ (N : ℝ)⁻¹ * (∫ _s in (0 : ℝ)..LJ, (H * etaScale β N) ^ (-(2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hLJ hi intervalIntegrable_const
            (fun s _ => (hb s).2)) (by positivity)
      _ = (N : ℝ)⁻¹ * (LJ * (H * etaScale β N) ^ (-(2 : ℝ))) := by simp
      _ ≤ (N : ℝ)⁻¹ * ((K * H) * (H * etaScale β N) ^ (-(2 : ℝ))) := by gcongr
      _ = _ := by
        rw [Real.rpow_neg hHη.le, Real.rpow_two]
        field_simp
        <;> ring
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    split_ifs
    · simpa only [one_div, one_mul] using
        (inv_anti₀ hslow (le_max_left S (phaseDist z z')))
    · exact inv_nonneg.mpr hslow.le

/-- **`slowKernel` is monotone in `L_J`**: for `0 ≤ L_J ≤ L_J'` (and `H > 0`)
`B_{L_J} ≤ B_{L_J'}`: the first term is `N⁻¹ ∫_0^{L_J}` of a nonnegative integrand, bounded by
`(H η)^{-2}` and measurable (`slowKernel_integrand_bound`), hence interval integrable on
`[0, L_J']` (`intervalIntegral.integral_mono_interval`); in the second term the condition
`∃ s ∈ [0, L_J], …` is monotone in `L_J`. -/
theorem slowKernel_mono_LJ {ω T β c C₀ : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1) {a LJ LJ' H : ℝ}
    (V S b Cc : ℝ) (hH : 0 < H) (h0 : 0 ≤ LJ) (hle : LJ ≤ LJ') (z z' : Phase) :
    slowKernel φ β N a LJ H V S b Cc z z' ≤ slowKernel φ β N a LJ' H V S b Cc z z' := by
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (mul_pos hN0 (Real.rpow_pos_of_pos hN0 _)) _
  have hHη : 0 < H * etaScale β N := mul_pos hH hη
  obtain ⟨hgm, hgb⟩ := slowKernel_integrand_bound hS hω (a := a) b Cc hHη z z'
  unfold slowKernel
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have hgi : IntervalIntegrable (fun s : ℝ =>
        if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b
        then (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0)
        volume 0 LJ' := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (h0.trans hle)]
      refine Integrable.mono' (g := fun _ => (H * etaScale β N) ^ (-(2 : ℝ)))
        (integrable_const _) hgm.aestronglyMeasurable (Filter.Eventually.of_forall (fun s => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (hgb s).1]
      exact (hgb s).2
    exact intervalIntegral.integral_mono_interval le_rfl h0 hle
      (Filter.Eventually.of_forall (fun s => (hgb s).1)) hgi
  · have hd : 0 ≤ phaseDist z z' := by unfold phaseDist; positivity
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.imp fun s hs => ⟨⟨hs.1.1, hs.1.2.trans hle⟩, hs.2⟩⟩ h2
    · exact one_div_nonneg.2 (hd.trans (le_max_right _ _))
    · exact le_rfl

/-- **Measurability of `slowKernel`**: `(z, z') ↦ B(z, z')` is measurable.  The integrand of the
first term is jointly measurable in `((z, z'), s)` (indicator of a measurable set times a
measurable function, the reference flow being jointly continuous,
`IsVlasovCharacteristic.continuous`), so its integrals over `Ioc 0 L_J` and `Ioc L_J 0` are
measurable (`MeasureTheory.StronglyMeasurable.integral_prod_right'`); the second term is a
constant times the indicator of a closed set (`isClosed_exists_refPos_le_loc`) times the
continuous `1/max(S, d(z, z'))`. -/
theorem slowKernel_measurable {ω T β c C₀ : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1) (a LJ H V S b Cc : ℝ) :
    Measurable (Function.uncurry (slowKernel φ β N a LJ H V S b Cc)) := by
  have hc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  have hY : Continuous (fun p : (Phase × Phase) × ℝ =>
      ‖refPos φ a p.2 p.1.1 - refPos φ a p.2 p.1.2‖) := by
    unfold refPos
    have h1 : Continuous (fun p : (Phase × Phase) × ℝ => φ (a + p.2) a p.1.1) :=
      hc.comp (by fun_prop : Continuous fun p : (Phase × Phase) × ℝ => (a + p.2, a, p.1.1))
    have h2 : Continuous (fun p : (Phase × Phase) × ℝ => φ (a + p.2) a p.1.2) :=
      hc.comp (by fun_prop : Continuous fun p : (Phase × Phase) × ℝ => (a + p.2, a, p.1.2))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  have hF : StronglyMeasurable (fun p : (Phase × Phase) × ℝ =>
      if H * etaScale β N ≤ b ∧ ‖refPos φ a p.2 p.1.1 - refPos φ a p.2 p.1.2‖ ≤ Cc * b then
        (H * etaScale β N + ‖refPos φ a p.2 p.1.1 - refPos φ a p.2 p.1.2‖) ^ (-(2 : ℝ))
      else 0) :=
    (Measurable.ite ((MeasurableSet.const _).inter
      (measurableSet_le hY.measurable measurable_const))
      ((measurable_const.add hY.measurable).pow_const _) measurable_const).stronglyMeasurable
  have hI : Measurable (fun q : Phase × Phase => ∫ s in (0 : ℝ)..LJ,
      (if H * etaScale β N ≤ b ∧ ‖refPos φ a s q.1 - refPos φ a s q.2‖ ≤ Cc * b then
        (H * etaScale β N + ‖refPos φ a s q.1 - refPos φ a s q.2‖) ^ (-(2 : ℝ)) else 0)) :=
    ((hF.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) LJ))).sub
      (hF.integral_prod_right' (ν := volume.restrict (Set.Ioc LJ (0 : ℝ))))).measurable
  have hd : Continuous (fun q : Phase × Phase => phaseDist q.1 q.2) := by
    unfold phaseDist; fun_prop
  have hex := isClosed_exists_refPos_le_loc hω hS.sol hS.char a LJ (Cc * H * etaScale β N)
  have hII : Measurable (fun q : Phase × Phase =>
      (if phaseDist q.1 q.2 ≤ Cc * V ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos φ a s q.1 - refPos φ a s q.2‖ ≤ Cc * H * etaScale β N then
        1 / max S (phaseDist q.1 q.2) else 0)) :=
    Measurable.ite ((isClosed_le hd continuous_const).measurableSet.inter hex.measurableSet)
      (measurable_const.div (measurable_const.max hd.measurable)) measurable_const
  exact (hI.const_mul _).add (hII.const_mul _)

set_option maxHeartbeats 900000 in
/-- Spatial integration and a path-tube estimate for the two terms of the kernel. -/
theorem slow_kernel_bounds : SlowKernelBoundsStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  let K := max T 1
  let Cp := max K Cc
  have hK : 1 ≤ K := le_max_right _ _
  have hCp : 1 ≤ Cp := hK.trans (le_max_left _ _)
  have hc : 0 < Cc := by linarith
  obtain ⟨_, D, _, _, hD, _, hconst⟩ := pathAux_consts hP
  obtain ⟨C, hTube⟩ := pathtube_bound ω T β c C₀ κ χ W n fin ϕ Cg hP Cp hCp
  let J := (volume (Metric.ball (0 : Pos) 1)).toReal
  let A := J * D
  let E := max C 0 * Cc ^ 5
  let Ctot := K + 3 * A * Cc * K + 2 * E + 1
  have hA : 0 ≤ A := mul_nonneg ENNReal.toReal_nonneg hD
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hCtot : 1 ≤ Ctot := by dsimp [Ctot]; nlinarith [mul_nonneg hA (mul_nonneg hc.le (zero_le_one.trans hK))]
  refine ⟨Ctot, ?_⟩
  intro f φ N Kε hS U H a LJ hs
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hN := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hH, hH1, _, _, hηS, hS0, _, _⟩ := slow_path_exp hP.β_mem hN hs
  have hη : 0 < etaScale β N := by unfold etaScale cutoffScale; positivity
  have hLJ0 : 0 ≤ LJ := by
    rcases hs with ⟨_, _, h, _, _⟩ | ⟨_, _, _, _, h, _, _⟩
    · rw [h]; exact hP.T_pos.le
    · exact h
  have hLJ : LJ ≤ K * H := by
    rcases hs with ⟨h, _, hLJ', _, _⟩ | ⟨_, _, _, _, _, hLJ', _⟩
    · rw [h, hLJ', mul_one]
      exact le_max_left _ _
    · exact hLJ'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hH.le)
  have htime : 0 ≤ a ∧ a + LJ ≤ T := by
    rcases hs with ⟨_, h, hLJ', _, _⟩ | ⟨_, _, _, ⟨q, p, h, _, _⟩, _, _, hT⟩
    · rw [h, hLJ', zero_add]
      exact ⟨le_rfl, le_rfl⟩
    · refine ⟨?_, hT⟩
      rw [h]
      positivity
  obtain ⟨ha0, haT⟩ := htime
  have ha : a ∈ Set.Icc (0 : ℝ) T := ⟨ha0, by linarith⟩
  let V := (rangeOf β).Vcut N H U
  let S := (rangeOf β).Sslow β N H U
  let b := (rangeOf β).bsc N
  let η := etaScale β N
  have hV : 0 < V := by
    dsimp [V, PathRange.Vcut]
    exact mul_pos (inv_pos.mpr hH) (Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN]) _)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith [one_lt_lScale hN]) _
  have hηV : η ≤ V := by
    have hL := one_lt_lScale hN
    have hL0 : 0 < lScale N := by linarith
    have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
      unfold rangeOf
      split_ifs <;> simp
    obtain ⟨_, _, hh0, hh1, hz0, _, _, _⟩ := scale_exponents hr hN hs
    have hQ : 9 ≤ QExp β := by unfold QExp; linarith [hP.β_mem.2]
    have hHinv : H⁻¹ = lScale N ^ hExpo N H := by
      unfold hExpo
      rw [Real.rpow_neg hL0.le, Real.rpow_logb hL0 hL.ne' hH]
    unfold η V PathRange.Vcut
    rw [etaScale_eq β (by omega), hHinv, ← Real.rpow_add hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    unfold PathRange.theta
    rcases hr with h | h <;> rw [h] at hh1 hz0 ⊢ <;>
      norm_num [stdRange, extRange] at hh1 hz0 ⊢ <;> linarith
  let g := referenceDensity ϕ Cg W fin φ N
  let μ := vlasovMeasure g a
  letI : IsProbabilityMeasure μ := vlasovMeasure_ref_isProb hP hS ha
  obtain ⟨_, hR, _⟩ := hconst f φ N Kε hS
  have hball1 : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ z r, 0 ≤ r →
      μ {z' | ‖refPos φ a s z - refPos φ a s z'‖ ≤ r} ≤ ENNReal.ofReal (A * r ^ 3) := by
    intro s hst z r hr
    have ht : a + s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hst.1], by linarith [hst.2]⟩
    have hx := pathAux_pos_ball_le hω hS.sol hS.char (g := g)
      (ι := initialReference ϕ Cg W fin N) (fun t z => rfl) (t₀ := a) (s := s) (hR _ ht) (refPos φ a s z) hr
    rw [show {z' | ‖refPos φ a s z - refPos φ a s z'‖ ≤ r} =
      {z' | ‖refPos φ a s z' - refPos φ a s z‖ ≤ r} by
        ext z'; exact Eq.to_iff (congrArg (· ≤ r) (norm_sub_rev _ _))]
    refine hx.trans_eq ?_
    have hj : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal J :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [hj, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [A]
    ring
  change (∀ z : Phase, (N : ℝ) * ∫ z', slowKernel φ β N a LJ H V S b Cc z z' ∂μ ≤
       Ctot * (H * b + N * H ^ 3 * η ^ 4 * V ^ 3)) ∧ _
  refine ⟨?_, ?_⟩
  swap
  · intro z z'
    refine (slowKernel_abs_le hS hω hH hS0 hLJ0 hLJ z z').trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_right
      (by dsimp [Ctot]; nlinarith [mul_nonneg hA (mul_nonneg hc.le (zero_le_one.trans hK))]) (by positivity))
      (le_mul_of_one_le_left (by positivity) hCtot)).trans_eq (mul_add _ _ _).symm
  intro z
  let d (s : ℝ) (z' : Phase) := ‖refPos φ a s z - refPos φ a s z'‖
  let F (z' : Phase) (s : ℝ) := if H * η ≤ b ∧ d s z' ≤ Cc * b
    then (H * η + d s z') ^ (-(2 : ℝ)) else 0
  let Q : Set Phase := {z' | phaseDist z z' ≤ Cc * V ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, d s z' ≤ Cc * H * η}
  let Dp (z' : Phase) := max S (phaseDist z z')
  let B (z' : Phase) := Q.indicator (fun x => (Dp x) ^ (-(1 : ℝ))) z'
  have hcφ := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  have hd : Continuous (Function.uncurry (fun z' s => d s z')) := by
    unfold Function.uncurry d refPos
    exact ((continuous_fst.comp (hcφ.comp (by fun_prop :
      Continuous fun p : Phase × ℝ => (a + p.2, a, z)))).sub
      (continuous_fst.comp (hcφ.comp (by fun_prop :
        Continuous fun p : Phase × ℝ => (a + p.2, a, p.1))))).norm
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite ((MeasurableSet.const _).inter (measurableSet_le hd.measurable measurable_const))
      ((measurable_const.add hd.measurable).pow_const _) measurable_const
  have hFd (s : ℝ) (z' : Phase) : 0 ≤ F z' s := by
    dsimp [F, d, η]
    split_ifs <;> positivity
  have hDp : Continuous Dp := by unfold Dp phaseDist; fun_prop
  have hdphase : Continuous (fun z' => phaseDist z z') := by unfold phaseDist; fun_prop
  have hQ : MeasurableSet Q := by
    have hh := isClosed_exists_refPos_le_loc hω hS.sol hS.char a LJ (Cc * H * η)
    exact (isClosed_le hdphase continuous_const).measurableSet.inter
      (hh.preimage (continuous_const.prodMk continuous_id)).measurableSet
  have hB : Measurable B := (hDp.measurable.pow_const _).indicator hQ
  have hB0 (z' : Phase) : 0 ≤ B z' := by
    change 0 ≤ Q.indicator (fun x => (Dp x) ^ (-(1 : ℝ))) z'
    by_cases hz : z' ∈ Q
    · rw [Set.indicator_of_mem hz]
      exact Real.rpow_nonneg (hS0.le.trans (le_max_left _ _)) _
    · rw [Set.indicator_of_notMem hz]
  have hFint (z' : Phase) : IntegrableOn (F z') (Set.Ioc 0 LJ) := by
    obtain ⟨hm, hh⟩ := slowKernel_integrand_bound hS hω (a := a) b Cc (mul_pos hH hη) z z'
    exact Integrable.mono' (g := fun _ => (H * η) ^ (-(2 : ℝ))) (integrable_const _)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFd s z')]
        exact (hh s).2))
  have hFsingle (s : ℝ) (hst : s ∈ Set.Ioc 0 LJ) :
      (∫⁻ z', ENNReal.ofReal (F z' s) ∂μ) ≤ ENNReal.ofReal (3 * A * (Cc * b)) := by
    let R : ℝ := Cc * b
    let B0 : Set Phase := {z' | d s z' ≤ R}
    have hR0 : 0 < R := mul_pos hc hb
    have hds : Measurable (d s) := hd.measurable.of_uncurry_right (y := s)
    have hh := slowKernel_spatial_lintegral_le μ hds (fun x => norm_nonneg _)
      (mul_pos hH hη) hR0 hA (fun r hr => hball1 s ⟨hst.1.le, hst.2⟩ z r hr)
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (show F x s ≤
        B0.indicator (fun y => (H * η + d s y) ^ (-(2 : ℝ))) x from ?_)).trans hh
    by_cases hx : x ∈ B0
    · rw [Set.indicator_of_mem hx]
      dsimp [F]
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (by positivity) _
    · rw [Set.indicator_of_notMem hx]
      dsimp [F]
      split_ifs with h
      · exact (hx h.2).elim
      · exact le_rfl
  have hT : (∫⁻ z', ENNReal.ofReal (∫ s in (0 : ℝ)..LJ, F z' s) ∂μ) ≤
      ENNReal.ofReal (LJ * (3 * A * (Cc * b))) := by
    simp_rw [intervalIntegral.integral_of_le hLJ0,
      fun z' => ofReal_integral_eq_lintegral_ofReal (hFint z') (Filter.Eventually.of_forall
        (fun s => hFd s z'))]
    rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) LJ))
      (f := fun z' s => ENNReal.ofReal (F z' s))
      (ENNReal.measurable_ofReal.comp hF).aemeasurable]
    calc
      _ ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) LJ, ENNReal.ofReal (3 * A * (Cc * b)) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hFsingle)
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
        ← ENNReal.ofReal_mul hLJ0]
  have hqball (w : ℝ) (hw : η ≤ w) :
      μ {z' | phaseDist z z' ≤ Cp * w ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
        d s z' ≤ Cc * H * η} ≤ ENNReal.ofReal (max C 0 * Cc ^ 2 * H ^ 3 * η ^ 2 * w ^ 4) := by
    have hw' : 0 ≤ w := hη.le.trans hw
    have hx := hTube f φ N Kε hS a ha H LJ w (Cc * H * η) hH hH1 hLJ0
      (hLJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le)) haT hw
      (by positivity) (by
        calc Cc * H * η ≤ Cc * H * w := mul_le_mul_of_nonneg_left hw (by positivity)
             _ ≤ Cp * H * w := mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le) hw')
      z (fun _ => 0) rfl (fun s s' => by simp; positivity)
    simp only [add_zero] at hx
    refine hx.trans (ENNReal.ofReal_le_ofReal ?_)
    have hm' : 0 ≤ min (w ^ 3) 1 := by positivity
    calc C * H * w * min (w ^ 3) 1 * (Cc * H * η) ^ 2
        ≤ max C 0 * H * w * min (w ^ 3) 1 * (Cc * H * η) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hw')
            hm') (sq_nonneg _)
      _ ≤ max C 0 * H * w * w ^ 3 * (Cc * H * η) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hBin : (∫⁻ z', ENNReal.ofReal (B z') ∂μ) ≤ ENNReal.ofReal (2 * E * H ^ 3 * η ^ 2 * V ^ 3) := by
    let R := Cc * V
    let M := max C 0 * Cc ^ 2 * H ^ 3 * η ^ 2
    have hR0 : 0 < R := mul_pos hc hV
    have hηR : η ≤ R := hηV.trans (le_mul_of_one_le_left hV.le hCc)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hsmall : μ Q ≤ ENNReal.ofReal (M * R ^ (4 : ℝ)) := by
      rw [show R ^ (4 : ℝ) = R ^ (4 : ℕ) by norm_num]
      refine (measure_mono ?_).trans (hqball R hηR)
      intro x hx
      exact ⟨hx.1.trans (le_mul_of_one_le_left hR0.le hCp), hx.2⟩
    have hball (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
        μ (Q ∩ {x | Dp x ≤ R * r}) ≤ ENNReal.ofReal ((M * R ^ (4 : ℝ)) * r ^ (4 : ℝ)) := by
      by_cases hw : η ≤ R * r
      · have hsub : Q ∩ {x | Dp x ≤ R * r} ⊆
            {x | phaseDist z x ≤ Cp * (R * r) ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
              d s x ≤ Cc * H * η} := by
          intro x hx
          exact ⟨((le_max_right S (phaseDist z x)).trans hx.2).trans
            (le_mul_of_one_le_left (hη.le.trans hw) hCp), hx.1.2⟩
        refine (measure_mono hsub).trans ?_
        rw [show R ^ (4 : ℝ) = R ^ (4 : ℕ) by norm_num,
          show r ^ (4 : ℝ) = r ^ (4 : ℕ) by norm_num,
          mul_assoc M (R ^ (4 : ℕ)) (r ^ (4 : ℕ)), ← mul_pow R r 4]
        exact hqball (R * r) hw
      · have he : Q ∩ {x | Dp x ≤ R * r} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro x hx
          exact hw (hηS.trans ((le_max_left _ _).trans hx.2))
        rw [he, measure_empty]
        positivity
    have hi := slowKernel_inverse_lintegral_le μ hQ hDp.measurable
      (fun x => hS0.trans_le (le_max_left S (phaseDist z x))) hR0
      (show 0 ≤ M * R ^ (4 : ℝ) by positivity) (p := 1) (by norm_num) (by norm_num) hsmall hball
    refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
    have hx : R ^ (-(1 : ℝ)) * (M * R ^ (4 : ℝ) + M * R ^ (4 : ℝ) * (-(-(4 : ℝ) / 1 + 1)⁻¹)) =
        (4 / 3) * M * R ^ 3 := by
      norm_num [Real.rpow_neg_one, Real.rpow_natCast]
      field_simp
      <;> ring
    rw [hx]
    have heq : M * R ^ 3 = E * H ^ 3 * η ^ 2 * V ^ 3 := by dsimp [M, R, E]; ring
    calc _ = (4 / 3) * (M * R ^ 3) := by ring
         _ ≤ 2 * (M * R ^ 3) := by gcongr; norm_num
         _ = _ := by rw [heq]; ring
  have hmeas : Measurable (slowKernel φ β N a LJ H V S b Cc z) :=
    (slowKernel_measurable hS hω a LJ H V S b Cc).of_uncurry_left
  have hK0 := slowKernel_nonneg φ β N (a := a) V S b Cc hLJ0 hH.le z
  have hsplit (z' : Phase) : slowKernel φ β N a LJ H V S b Cc z z' =
      (N : ℝ)⁻¹ * (∫ s in (0 : ℝ)..LJ, F z' s) + η ^ 2 * B z' := by
    unfold slowKernel
    congr 1
    congr 1
    change (if z' ∈ Q then 1 / Dp z' else 0) =
      Q.indicator (fun x => (Dp x) ^ (-(1 : ℝ))) z'
    by_cases hz : z' ∈ Q
    · rw [Set.indicator_of_mem hz, Real.rpow_neg_one, if_pos hz, one_div]
    · rw [Set.indicator_of_notMem hz, if_neg hz]
  have hsum : (∫⁻ z', ENNReal.ofReal (slowKernel φ β N a LJ H V S b Cc z z') ∂μ) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * (LJ * (3 * A * (Cc * b))) +
        η ^ 2 * (2 * E * H ^ 3 * η ^ 2 * V ^ 3)) := by
    have hf0 z' : 0 ≤ ∫ s in (0 : ℝ)..LJ, F z' s :=
      intervalIntegral.integral_nonneg hLJ0 (fun s _ => hFd s z')
    simp_rw [hsplit, fun z' => ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.mpr hN0.le) (hf0 z')) (mul_nonneg (sq_nonneg η) (hB0 z')),
      ENNReal.ofReal_mul (inv_nonneg.mpr hN0.le), ENNReal.ofReal_mul (sq_nonneg η)]
    have hmB : Measurable (fun z' : Phase => ENNReal.ofReal (η ^ 2) * ENNReal.ofReal (B z')) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp hB)
    rw [lintegral_add_right (μ := μ)
      (fun z' : Phase => ENNReal.ofReal ((N : ℝ)⁻¹) *
        ENNReal.ofReal (∫ s in (0 : ℝ)..LJ, F z' s)) hmB,
      lintegral_const_mul' (ENNReal.ofReal ((N : ℝ)⁻¹))
        (fun z' => ENNReal.ofReal (∫ s in (0 : ℝ)..LJ, F z' s)) ENNReal.ofReal_ne_top,
      lintegral_const_mul' (ENNReal.ofReal (η ^ 2))
        (fun z' => ENNReal.ofReal (B z')) ENNReal.ofReal_ne_top]
    refine le_trans ?_ (show ENNReal.ofReal ((N : ℝ)⁻¹) *
        ENNReal.ofReal (LJ * (3 * A * (Cc * b))) + ENNReal.ofReal (η ^ 2) *
          ENNReal.ofReal (2 * E * H ^ 3 * η ^ 2 * V ^ 3) = _ by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (inv_nonneg.mpr hN0.le),
        ENNReal.ofReal_mul (sq_nonneg η)]).le
    gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hK0) hmeas.aestronglyMeasurable]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine (mul_le_mul_of_nonneg_left hreal hN0.le).trans ?_
  rw [show (N : ℝ) * ((N : ℝ)⁻¹ * (LJ * (3 * A * (Cc * b))) +
    η ^ 2 * (2 * E * H ^ 3 * η ^ 2 * V ^ 3)) =
      LJ * (3 * A * (Cc * b)) + 2 * E * (N * H ^ 3 * η ^ 4 * V ^ 3) by
    field_simp
    <;> ring]
  refine (add_le_add (mul_le_mul_of_nonneg_right hLJ (by positivity)) le_rfl).trans ?_
  rw [mul_add, show K * H * (3 * A * (Cc * b)) = (3 * A * Cc * K) * (H * b) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [Ctot]; linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by dsimp [Ctot]; nlinarith [mul_nonneg hA (mul_nonneg hc.le (zero_le_one.trans hK))])
      (by positivity))

/-- For `e > 0` and any `A`, eventually `A ≤ L^e`. -/
theorem lScale_rpow_eventually {e : ℝ} (he : 0 < e) (A : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A ≤ lScale N ^ e := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (e / 42)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A)
  refine ⟨N₀, fun N hN => ?_⟩
  have e' : lScale N ^ e = (N : ℝ) ^ (e / 42) := by
    unfold lScale; rw [← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
  rw [e']; exact hN₀ N hN

open Classical in
/-- **Lemma `delete` for the kernel `B`** (rev3 L1786-1803): with `y = L^{δ/4} ≥ 1`,
`K₁ ≤ y²`, `λ = C_dom y²/(C_c ξ)`, if `λ B` satisfies the hypotheses of `delete_rows_rare` (with the
integral bound `(1 + C_g) max(C_kb, 0) · 2 L^{-δ} ξ` for `N ∫ B dμ`) then more than `C_c ℳ/2`
labels `j` with `C_dom ∑_{k ≠ j} B(z_j, z_k) > C_c L^{-δ/4} ξ` occur with probability
`≤ e^{-c P_* log N}`, `P_* = C_c ℳ/(2 C_d)`. -/
theorem slow_rows_delete {N : ℕ} (hN : 2 ≤ N) {μ : Measure Phase} [IsProbabilityMeasure μ]
    {G : Phase → Phase → ℝ} (hGm : Measurable (Function.uncurry G))
    (hGs : ∀ z z', G z z' = G z' z) (hG0 : ∀ z z', 0 ≤ G z z')
    {θ σ₀ cd Cd C₁ Cc Cdom Cg Ckb ξ M : ℝ} (hθ : θ = deltaPath / 168) (hσ₀ : 0 < σ₀)
    (hCd : 1 ≤ Cd) (hCc : 1 ≤ Cc)
    (hCdom : 0 < Cdom) (hCg : 0 < Cg) (hξ : 0 < ξ)
    (hC₁ : C₁ = (1 + Cg) * (2 * Cdom * max Ckb 0 / Cc))
    (hK₁ : 2 * Cdom * max Ckb 0 / Cc ≤ lScale N ^ (deltaPath / 2))
    (hPstar : (N : ℝ) ^ θ ≤ Cc * M / (2 * Cd))
    (hsup : ∀ z z', G z z' ≤ max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * ξ)))
    (hint : ∀ z, (N : ℝ) * ∫ z', G z z' ∂μ ≤
      (1 + Cg) * (max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * ξ))))
    (hdel : ∀ K : Phase → Phase → ℝ, Measurable (Function.uncurry K) →
      (∀ z z', K z z' = K z' z) → (∀ z z', 0 ≤ K z z' ∧ K z z' ≤ 2) →
      (∀ z, (N : ℝ) * ∫ z', K z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀) →
      ∀ Pstar : ℝ, (N : ℝ) ^ θ ≤ Pstar →
        Measure.pi (fun _ : Fin N => μ)
            {Z | Cd * Pstar < ((Finset.univ.filter (fun j : Fin N =>
              (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(cd * Pstar * Real.log N)))) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | Cc / 2 * M < ((Finset.univ.filter (fun j : Fin N =>
          Cc * lScale N ^ (-(deltaPath / 4)) * ξ <
            Cdom * ∑ k ∈ Finset.univ.erase j, G (Z j) (Z k))).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(cd * (Cc * M / (2 * Cd)) * Real.log N))) := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set y : ℝ := lScale N ^ (deltaPath / 4) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hL.le (by unfold deltaPath; norm_num)
  have hy0 : 0 < y := by linarith
  have hy2 : lScale N ^ (deltaPath / 2) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
  have hy4 : lScale N ^ (-deltaPath) = (y ^ 4)⁻¹ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
    congr 1; push_cast; ring
  have hy1' : lScale N ^ (-(deltaPath / 4)) = y⁻¹ := by rw [hy, Real.rpow_neg hL0.le]
  have hNθ : (N : ℝ) ^ θ = y := by
    have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0.le]; norm_num
    rw [hNL, ← Real.rpow_mul hL0.le, hθ, hy]; congr 1; ring
  set K₁ : ℝ := 2 * Cdom * max Ckb 0 / Cc with hK₁def
  have hK₁0 : 0 ≤ K₁ := by positivity
  rw [hy2] at hK₁
  rw [hy4] at hsup hint
  rw [hy1']
  set lam : ℝ := Cdom * y ^ 2 / (Cc * ξ) with hlam
  have hlam0 : 0 < lam := by positivity
  have hCc0 : 0 < Cc := by linarith
  have hmain : lam * (max Ckb 0 * (2 * ((y ^ 4)⁻¹ * ξ))) = K₁ / y ^ 2 := by
    rw [hlam, hK₁def]; field_simp
  have hK₁y : K₁ / y ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hK₁
  have hK₁y' : K₁ / y ^ 2 ≤ K₁ := div_le_self hK₁0 (by nlinarith)
  set K : Phase → Phase → ℝ := fun z z' => lam * G z z' with hKdef
  have hKm : Measurable (Function.uncurry K) := hGm.const_mul lam
  have hKs : ∀ z z', K z z' = K z' z := fun z z' => by simp only [hKdef, hGs z z']
  have hKb : ∀ z z', 0 ≤ K z z' ∧ K z z' ≤ 2 := fun z z' => by
    refine ⟨mul_nonneg hlam0.le (hG0 z z'), ?_⟩
    have := mul_le_mul_of_nonneg_left (hsup z z') hlam0.le
    simp only [hKdef]; linarith
  have hKi : ∀ z, (N : ℝ) * ∫ z', K z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀ := fun z => by
    have e : (N : ℝ) * ∫ z', K z z' ∂μ = lam * ((N : ℝ) * ∫ z', G z z' ∂μ) := by
      simp only [hKdef]; rw [integral_const_mul]; ring
    have h1 := mul_le_mul_of_nonneg_left (hint z) hlam0.le
    have h2 : lam * ((1 + Cg) * (max Ckb 0 * (2 * ((y ^ 4)⁻¹ * ξ)))) = (1 + Cg) * (K₁ / y ^ 2) := by
      rw [← hmain]; ring
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ σ₀ :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hσ₀.le
    rw [e]
    refine h1.trans ?_
    rw [h2, hC₁]
    have h4 : 0 ≤ (1 + Cg) * K₁ := by positivity
    calc (1 + Cg) * (K₁ / y ^ 2) ≤ (1 + Cg) * K₁ :=
          mul_le_mul_of_nonneg_left hK₁y' (by linarith)
      _ ≤ (1 + Cg) * K₁ * (N : ℝ) ^ σ₀ := le_mul_of_one_le_right h4 h3
  refine le_trans (measure_mono ?_) (hdel K hKm hKs hKb hKi _ hPstar)
  intro Z hZ
  have hZ' : Cc / 2 * M < ((Finset.univ.filter (fun j : Fin N =>
      Cc * y⁻¹ * ξ < Cdom * ∑ k ∈ Finset.univ.erase j, G (Z j) (Z k))).card : ℝ) := hZ
  show Cd * (Cc * M / (2 * Cd)) < ((Finset.univ.filter (fun j : Fin N =>
      (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k))).card : ℝ)
  have hCdM : Cd * (Cc * M / (2 * Cd)) = Cc / 2 * M := by field_simp
  rw [hCdM]
  refine hZ'.trans_le ?_
  rw [Nat.cast_le]
  refine Finset.card_le_card ?_
  intro j hj'
  rw [Finset.mem_filter] at hj' ⊢
  refine ⟨hj'.1, ?_⟩
  have hj := hj'.2
  have hsum : ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k) =
      (Cdom * ∑ k ∈ Finset.univ.erase j, G (Z j) (Z k)) * (y ^ 2 / (Cc * ξ)) := by
    simp only [hKdef]; rw [← Finset.mul_sum, hlam]; ring
  have hyy : y = (Cc * y⁻¹ * ξ) * (y ^ 2 / (Cc * ξ)) := by field_simp
  rw [hNθ, hsum]
  calc y = (Cc * y⁻¹ * ξ) * (y ^ 2 / (Cc * ξ)) := hyy
    _ < _ := mul_lt_mul_of_pos_right hj (by positivity)

/-- The kernel quantities of the hypotheses of `slow_rows_step` at the scale `(U, H, a, L_J)`:
`G = slowKernel` with `V`, `S`, `b` of the scale and comparison constant `C_k`. -/
noncomputable abbrev slowKernelAt (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (a LJ H U Ck : ℝ) :
    Phase → Phase → ℝ :=
  slowKernel φ β N a LJ H ((rangeOf β).Vcut N H U) ((rangeOf β).Sslow β N H U) ((rangeOf β).bsc N)
    Ck

open Classical in
/-- **The common step of `impulse_below_V_marks`** (rev3 L1786-1803): at a scale `(U, H, a, L_J)`
and for a probability law `μ` with `N ∫ B dμ ≤ (1 + C_g) max(C_kb, 0) 2 L^{-δ} ξ`, more than
`C_c ℳ/2` labels with `C_dom ∑_k B > C_c L^{-δ/4} ξ` occur with `μ^{⊗N}`-probability
`≤ e^{-c P_* log N}`, `P_* = C_c ℳ/(2 C_d)` (`slow_kernel_exp`, `slow_rows_delete`). -/
theorem slow_rows_step {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Δ Ck Ckb θ σ₀ cd Cd C₁ Cc Cdom U H a : ℝ}
    (hθ : θ = deltaPath / 168) (hσ₀ : 0 < σ₀) (hCd1 : 1 ≤ Cd) (hCc : 1 ≤ Cc) (hCdom : 0 < Cdom)
    (hC₁ : C₁ = (1 + Cg) * (2 * Cdom * max Ckb 0 / Cc))
    (hK₁ : 2 * Cdom * max Ckb 0 / Cc ≤ lScale N ^ (deltaPath / 2))
    (h6 : 2 * Cd ≤ lScale N ^ (4 - deltaPath / 4))
    (hsupB : ∀ LJ' : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ' → ∀ z z',
      |slowKernelAt φ β N a LJ' H U Ck z z'| ≤
        Ckb * (((N : ℝ) * H * etaScale β N ^ 2)⁻¹ +
          etaScale β N ^ 2 / (rangeOf β).Sslow β N H U))
    (hdel : ∀ μ : Measure Phase, IsProbabilityMeasure μ → ∀ K : Phase → Phase → ℝ,
      Measurable (Function.uncurry K) → (∀ z z', K z z' = K z' z) →
      (∀ z z', 0 ≤ K z z' ∧ K z z' ≤ 2) →
      (∀ z, (N : ℝ) * ∫ z', K z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀) →
      ∀ Pstar : ℝ, (N : ℝ) ^ θ ≤ Pstar →
        Measure.pi (fun _ : Fin N => μ)
            {Z | Cd * Pstar < ((Finset.univ.filter (fun j : Fin N =>
              (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(cd * Pstar * Real.log N))))
    (LJ' : ℝ) (hs' : IsPathScale (rangeOf β) N T Δ U H a LJ') (μ : Measure Phase)
    (hμ : IsProbabilityMeasure μ)
    (hint : ∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJ' H U Ck z z' ∂μ ≤
        (1 + Cg) * (max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U)))) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | Cc / 2 * (rangeOf β).Mcal N H U < ((Finset.univ.filter (fun j : Fin N =>
          Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
            Cdom * slowRowSum φ β N a LJ' H U Ck Z j)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(cd * (Cc * (rangeOf β).Mcal N H U / (2 * Cd)) *
        Real.log N))) := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hCg : 0 < Cg := hP.moll_const.1
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hNθ : (N : ℝ) ^ θ = lScale N ^ (deltaPath / 4) := by
    have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0.le]; norm_num
    rw [hNL, ← Real.rpow_mul hL0.le, hθ]; congr 1; ring
  obtain ⟨hξ, hH0, -, hY⟩ := slow_kernel_exp hP.β_mem hN2 hs'
  have hLJ'0 : 0 ≤ LJ' := by
    rcases hs' with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, h0, -⟩
    · exact hP.T_pos.le
    · exact h0
  have hM4 := Mcal_ge_four (β := β) hN2 hs'
  have hY0 : 0 ≤ ((N : ℝ) * H * etaScale β N ^ 2)⁻¹ +
      etaScale β N ^ 2 / (rangeOf β).Sslow β N H U := by
    have : 0 ≤ (rangeOf β).Sslow β N H U := by
      unfold PathRange.Sslow etaScale cutoffScale; positivity
    have : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
    positivity
  have hsup : ∀ z z', slowKernelAt φ β N a LJ' H U Ck z z' ≤
      max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U)) := fun z z' =>
    (le_abs_self _).trans ((hsupB LJ' hs' z z').trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hY0).trans
        (mul_le_mul_of_nonneg_left hY (le_max_right _ _))))
  have hPstar : (N : ℝ) ^ θ ≤ Cc * (rangeOf β).Mcal N H U / (2 * Cd) := by
    rw [hNθ, le_div_iff₀ (by positivity)]
    have e : lScale N ^ (deltaPath / 4) * lScale N ^ (4 - deltaPath / 4) =
        lScale N ^ (4 : ℝ) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hy0 : 0 ≤ lScale N ^ (deltaPath / 4) := (Real.rpow_pos_of_pos hL0 _).le
    have hM0 : 0 ≤ (rangeOf β).Mcal N H U := (Real.rpow_nonneg hL0.le _).trans hM4
    nlinarith [mul_le_mul_of_nonneg_left h6 hy0]
  exact slow_rows_delete hN2 (slowKernel_measurable hS hω a LJ' H _ _ _ Ck)
    (slowKernel_symm φ β N a LJ' H _ _ _ Ck) (slowKernel_nonneg φ β N _ _ _ Ck hLJ'0 hH0.le)
    hθ hσ₀ hCd1 hCc hCdom hCg hξ hC₁ hK₁ hPstar hsup hint (hdel μ hμ)

open Classical in
/-- **Global scales of `impulse_below_V_marks`** (rev3 L1748-1750, L1786-1803): at a start
`(U, H, a)` of a global scale (`a = 0`, `H = 1`, `L_J = T`) the marks `Φ_0 Z₀ = Z₀` are i.i.d.
`f_in dz`; `slow_rows_step` with the integral bound from `initial_integral_le` gives probability
`≤ N^{-D}`. -/
theorem impulse_marks_global {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {Δ Ck Ckb cd Cd Cc Cdom D U H a : ℝ}
    (hcd : 0 < cd) (hCd1 : 1 ≤ Cd) (hCc : 1 ≤ Cc)
    (h7 : 2 * Cd * D / cd ≤ lScale N ^ (4 : ℝ))
    (hKB : ∀ LJ' : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ' →
      (∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJ' H U Ck z z'
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) ≤
        Ckb * (H * (rangeOf β).bsc N + N * H ^ 3 * etaScale β N ^ 4 *
          (rangeOf β).Vcut N H U ^ 3)) ∧
      (∀ z z', |slowKernelAt φ β N a LJ' H U Ck z z'| ≤
        Ckb * (((N : ℝ) * H * etaScale β N ^ 2)⁻¹ +
          etaScale β N ^ 2 / (rangeOf β).Sslow β N H U)))
    (hstep : ∀ LJ' : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ' →
      ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJ' H U Ck z z' ∂μ ≤
        (1 + Cg) * (max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U)))) →
      Measure.pi (fun _ : Fin N => μ)
          {Z | Cc / 2 * (rangeOf β).Mcal N H U < ((Finset.univ.filter (fun j : Fin N =>
            Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
              Cdom * slowRowSum φ β N a LJ' H U Ck Z j)).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(cd * (Cc * (rangeOf β).Mcal N H U / (2 * Cd)) *
          Real.log N)))) :
    initialLaw fin N {Z₀ | ∃ LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧
      ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
        ((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
          Z₀ Cc U H a LJ i).filter
        (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
          Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  by_cases hg : ∃ LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ
  swap
  · refine le_trans (measure_mono (t := (∅ : Set (Config N))) ?_) (by simp)
    rintro Z₀ ⟨LJ, hl, -⟩
    exact absurd ⟨LJ, hl⟩ hg
  obtain ⟨-, hH1, ha0, -, hkU, hUR⟩ := hg
  subst hH1 ha0
  have hs' : IsPathScale (rangeOf β) N T Δ U 1 0 T := Or.inl ⟨rfl, rfl, rfl, hkU, hUR⟩
  obtain ⟨hξ, -, hX, hY⟩ := slow_kernel_exp hP.β_mem hN2 hs'
  obtain ⟨hintB, hsupB⟩ := hKB T hs'
  have hX0 : 0 ≤ 1 * (rangeOf β).bsc N + N * 1 ^ 3 * etaScale β N ^ 4 *
      (rangeOf β).Vcut N 1 U ^ 3 := by
    have : 0 ≤ (rangeOf β).bsc N := by unfold PathRange.bsc; positivity
    have : 0 ≤ (rangeOf β).Vcut N 1 U := by unfold PathRange.Vcut; positivity
    have : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
    positivity
  have hint : ∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N 0 T 1 U Ck z z' ∂(initialMeasure fin) ≤
      (1 + Cg) * (max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N 1 U))) := by
    intro z
    have hm : Measurable (slowKernelAt φ β N 0 T 1 U Ck z) :=
      (slowKernel_measurable hS hω 0 T 1 _ _ _ Ck).of_uncurry_left
    have h1 := initial_integral_le hP hS hm
      (slowKernel_nonneg φ β N _ _ _ Ck hP.T_pos.le zero_le_one z)
      (fun z' => (le_abs_self _).trans (hsupB z z'))
    have h2 : Ckb * (1 * (rangeOf β).bsc N + N * 1 ^ 3 * etaScale β N ^ 4 *
        (rangeOf β).Vcut N 1 U ^ 3) ≤
        max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N 1 U)) := by
      refine (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0).trans
        (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      simpa using hX
    have h3 := mul_le_mul_of_nonneg_left h1 hN0.le
    have h4 := hintB z
    have hCg : 0 < Cg := hP.moll_const.1
    calc (N : ℝ) * ∫ z', slowKernelAt φ β N 0 T 1 U Ck z z' ∂(initialMeasure fin)
        ≤ (N : ℝ) * ((1 + Cg) * ∫ z', slowKernelAt φ β N 0 T 1 U Ck z z'
            ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) 0)) := h3
      _ = (1 + Cg) * ((N : ℝ) * ∫ z', slowKernelAt φ β N 0 T 1 U Ck z z'
            ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h2) (by linarith)
  have hmain := hstep T hs' (initialMeasure fin) hprobm hint
  refine le_trans (measure_mono ?_) (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro Z₀ ⟨LJ, ⟨-, -, hLJ, -, -⟩, i, hi⟩
    rw [hLJ] at hi
    refine hi.trans_le ?_
    rw [Nat.cast_le]
    refine Finset.card_le_card ?_
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := hj.2
    rwa [hΦ.zero] at this
  · have hM4 := Mcal_ge_four (β := β) hN2 hs'
    have hDc : D ≤ cd * (Cc * (rangeOf β).Mcal N 1 U / (2 * Cd)) := by
      rw [div_le_iff₀ hcd] at h7
      have hM0 : 0 ≤ (rangeOf β).Mcal N 1 U := (Real.rpow_nonneg hL0.le _).trans hM4
      have e : cd * (Cc * (rangeOf β).Mcal N 1 U / (2 * Cd)) =
          cd * Cc * (rangeOf β).Mcal N 1 U / (2 * Cd) := by ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hM4 hcd.le,
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Cc - 1) hM0) hcd.le]
    calc Real.exp (-(cd * (Cc * (rangeOf β).Mcal N 1 U / (2 * Cd)) * Real.log N))
        ≤ Real.exp (-(D * Real.log N)) := by
          apply Real.exp_le_exp.2
          nlinarith [mul_le_mul_of_nonneg_right hDc hlogN]
      _ = (N : ℝ) ^ (-D) := by
          rw [Real.rpow_def_of_pos hN0]; ring_nf

open Classical in
/-- **Local scales of `impulse_below_V_marks`** (rev3 L1786-1803): at a start `(U, H, a)` of a
local scale, pass to the largest `L_J = min(H, T - a, (q+1)Δ - a)` (`slowKernel_mono_LJ`; the
index `q` is unique), then `eq:transfer` (`transfer_g`, `λ(a) ≤ B p` up to the stop) and
`slow_rows_step` under `μ_a^{⊗N}` with `ℳ log N ≫ p`: probability `≤ N^{-D}`. -/
theorem impulse_marks_local {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {B Cs Δ Ck Ckb cd Cd Cc Cdom D U H a : ℝ} (hΔ : 0 < Δ)
    (hCdom : 0 < Cdom)
    (har : ∀ P p M : ℝ, lScale N ^ (4 : ℝ) ≤ P → p ≤ P → P ≤ M →
      (N : ℝ) * Real.exp (-(cd / (2 * Cd) * (Cc * M) * Real.log N)) ≤
        (N : ℝ) ^ (-D) * Real.exp (-(B * p)))
    (hKB : ∀ LJ' : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ' →
      (∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJ' H U Ck z z'
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) ≤
        Ckb * (H * (rangeOf β).bsc N + N * H ^ 3 * etaScale β N ^ 4 *
          (rangeOf β).Vcut N H U ^ 3)) ∧
      (∀ z z', |slowKernelAt φ β N a LJ' H U Ck z z'| ≤
        Ckb * (((N : ℝ) * H * etaScale β N ^ 2)⁻¹ +
          etaScale β N ^ 2 / (rangeOf β).Sslow β N H U)))
    (hstep : ∀ LJ' : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ' →
      ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJ' H U Ck z z' ∂μ ≤
        (1 + Cg) * (max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U)))) →
      Measure.pi (fun _ : Fin N => μ)
          {Z | Cc / 2 * (rangeOf β).Mcal N H U < ((Finset.univ.filter (fun j : Fin N =>
            Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
              Cdom * slowRowSum φ β N a LJ' H U Ck Z j)).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(cd * (Cc * (rangeOf β).Mcal N H U / (2 * Cd)) *
          Real.log N)))) :
    initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
      (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
        B Cs ts Z₀ ∧
      ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        Cc / 2 * (rangeOf β).Mcal N H U <
          ((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).partners Z₀ Cc U H a LJ i).filter
          (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
            Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hCg : 0 < Cg := hP.moll_const.1
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hN2 := hS.two_le
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  by_cases hl : ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ
  swap
  · refine le_trans (measure_mono (t := (∅ : Set (Config N))) ?_) (by simp)
    rintro Z₀ ⟨ts, -, -, LJ, hl', -⟩
    exact absurd ⟨LJ, hl'⟩ hl
  obtain ⟨LJ₀, hkU, hUN, hHdef, ⟨q, p, haqp, hpH, haq⟩, h0, hLH, hLT⟩ := hl
  have hs₀ : IsPathScale (rangeOf β) N T Δ U H a LJ₀ :=
    Or.inr ⟨hkU, hUN, hHdef, ⟨q, p, haqp, hpH, haq⟩, h0, hLH, hLT⟩
  obtain ⟨hH0, hU0, -⟩ := scale_exponents hr hN2 hs₀
  have ha0 : 0 ≤ a := by rw [haqp]; positivity
  set LJm : ℝ := min H (min (T - a) ((q + 1) * Δ - a)) with hLJm
  have hLJm0 : 0 ≤ LJm := le_min hH0.le (le_min (by linarith) (by linarith))
  have hLJmH : LJm ≤ H := min_le_left _ _
  have hLJmT : a + LJm ≤ T := by
    have := (min_le_right H _).trans (min_le_left (T - a) ((q + 1) * Δ - a)); linarith
  have hLJmq : a + LJm ≤ (q + 1) * Δ := by
    have := (min_le_right H _).trans (min_le_right (T - a) ((q + 1) * Δ - a)); linarith
  have hsm : IsPathScale (rangeOf β) N T Δ U H a LJm :=
    Or.inr ⟨hkU, hUN, hHdef, ⟨q, p, haqp, hpH, hLJmq⟩, hLJm0, hLJmH, hLJmT⟩
  have haT : a ∈ Set.Icc (0 : ℝ) T := ⟨ha0, by linarith⟩
  have hμa := vlasovMeasure_ref_isProb hP hS haT
  obtain ⟨hξ, -, hX, hY⟩ := slow_kernel_exp hP.β_mem hN2 hsm
  have hintB := (hKB LJm hsm).1
  have hX0 : 0 ≤ H * (rangeOf β).bsc N + N * H ^ 3 * etaScale β N ^ 4 *
      (rangeOf β).Vcut N H U ^ 3 := by
    have : 0 ≤ (rangeOf β).bsc N := by unfold PathRange.bsc; positivity
    have : 0 ≤ (rangeOf β).Vcut N H U := by unfold PathRange.Vcut; positivity
    have : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
    positivity
  have h2 : Ckb * (H * (rangeOf β).bsc N + N * H ^ 3 * etaScale β N ^ 4 *
      (rangeOf β).Vcut N H U ^ 3) ≤
      max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0).trans
      (mul_le_mul_of_nonneg_left hX (le_max_right _ _))
  have h3 : 0 ≤ max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U)) := by
    have := le_max_right Ckb 0
    have := (Real.rpow_pos_of_pos hL0 (-deltaPath)).le
    positivity
  have hint : ∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJm H U Ck z z'
        ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) ≤
      (1 + Cg) * (max Ckb 0 * (2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U))) :=
    fun z => ((hintB z).trans h2).trans (le_mul_of_one_le_left h3 (by linarith))
  have hmain := hstep LJm hsm _ hμa hint
  have hPM := Pcal_le_Mcal_local (β := β) hN2 hU0 hHdef
  have hpP := pLong_le_Pcal hP.β_mem hP.κ_mem hN2
  have hM4 := Mcal_ge_four (β := β) hN2 hsm
  have hexp : Real.exp (-(cd * (Cc * (rangeOf β).Mcal N H U / (2 * Cd)) * Real.log N)) ≤
      (N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)) := by
    have e : cd * (Cc * (rangeOf β).Mcal N H U / (2 * Cd)) =
        cd / (2 * Cd) * (Cc * (rangeOf β).Mcal N H U) := by ring
    rw [e]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hN1).trans
      (har _ _ _ hM4 (hpP.trans hPM) le_rfl)
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem, hP.T_pos, hP.β_mem, hP.c_pos, hP.κ_mem, hP.datum, hP.mollifier, hP.moll_const⟩
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have htr := transfer_g ω T β c κ W n fin ϕ Cg hLD C₀ f φ hLS N hN2 Kε hS.kernel Φ hΦ a haT B
    {Z | Cc / 2 * (rangeOf β).Mcal N H U < ((Finset.univ.filter (fun j : Fin N =>
          Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
            Cdom * slowRowSum φ β N a LJm H U Ck Z j)).card : ℝ)}
  refine le_trans (measure_mono ?_) (htr.trans ?_)
  · rintro Z₀ ⟨ts, hts, hbs, LJ, hlj, hats, i, hi⟩
    refine ⟨?_, (hbs a ⟨ha0, hats⟩).1⟩
    obtain ⟨-, -, -, ⟨q', p', haqp', hpH', haq'⟩, h0', hLH', hLT'⟩ := hlj
    have hqq : (q' : ℝ) + 1 ≤ (q : ℝ) + 1 := by
      have h1 : (q' : ℝ) * Δ < ((q : ℝ) + 1) * Δ := by
        have : (0 : ℝ) ≤ (p' : ℝ) * H := by positivity
        nlinarith
      have h2 : (q' : ℝ) < (q : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hΔ.le
      have h3 : q' < q + 1 := by exact_mod_cast h2
      have h4 : q' ≤ q := by omega
      have h5 : (q' : ℝ) ≤ q := by exact_mod_cast h4
      linarith
    have hLJle : LJ ≤ LJm := by
      refine le_min hLH' (le_min (by linarith) ?_)
      nlinarith [mul_le_mul_of_nonneg_right hqq hΔ.le]
    show Cc / 2 * (rangeOf β).Mcal N H U < ((Finset.univ.filter (fun j : Fin N =>
          Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
            Cdom * slowRowSum φ β N a LJm H U Ck (Φ a Z₀) j)).card : ℝ)
    refine hi.trans_le ?_
    rw [Nat.cast_le]
    refine Finset.card_le_card ?_
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, hj.2.trans_le (mul_le_mul_of_nonneg_left ?_ hCdom.le)⟩
    exact Finset.sum_le_sum fun k _ => slowKernel_mono_LJ hS hω _ _ _ Ck hH0 h0' hLJle _ _
  · calc ENNReal.ofReal (Real.exp (B * pLong β κ N)) *
          Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
            {Z | Cc / 2 * (rangeOf β).Mcal N H U < ((Finset.univ.filter (fun j : Fin N =>
              Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
                Cdom * slowRowSum φ β N a LJm H U Ck Z j)).card : ℝ)}
        ≤ ENNReal.ofReal (Real.exp (B * pLong β κ N)) *
            ENNReal.ofReal ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) := by
          gcongr
          exact hmain.trans (ENNReal.ofReal_le_ofReal hexp)
      _ = ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [show Real.exp (B * pLong β κ N) * ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)))
            = (N : ℝ) ^ (-D) * (Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N)))
            by ring, ← Real.exp_add]
          simp

/-- rev3 L1786-1803 (B.5.9); see `ImpulseBelowVMarksStatement`.  Route: at the fixed start split
the scales into global (`impulse_marks_global`: marks i.i.d. `f_in dz`, `initial_integral_le`) and
local (`impulse_marks_local`: largest `L_J`, `eq:transfer`); both use `slow_rows_step`, i.e.
`slow_kernel_bounds`, the numerology `slow_kernel_exp` and Lemma `delete` (`delete_rows_rare`,
`θ = δ/168`, `P_* = C_c ℳ/(2 C_d)`). -/
theorem impulse_below_V_marks : ImpulseBelowVMarksStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Ck Cdom D hB hCs hΔ hCc hCk hCdom hD
  obtain ⟨Ckb, hKB⟩ := slow_kernel_bounds ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Ck hΔ hCk
  set θ : ℝ := deltaPath / 168 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; unfold deltaPath; norm_num
  obtain ⟨σ₀, hσ₀, cd, Cd, hcd, hCd1, hdel⟩ := delete_rows_rare hθ0
  set C₁ : ℝ := (1 + Cg) * (2 * Cdom * max Ckb 0 / Cc) with hC₁
  obtain ⟨N₀, hN₀⟩ := hdel C₁
  obtain ⟨N₄, harith⟩ := slow_local_arith (c' := cd / (2 * Cd)) (B := B) (D := D) (Cc := Cc)
    (by positivity) hCc hB hD
  obtain ⟨N₅, hN₅⟩ := lScale_rpow_eventually (e := deltaPath / 2) (by unfold deltaPath; norm_num)
    (2 * Cdom * max Ckb 0 / Cc)
  obtain ⟨N₆, hN₆⟩ := lScale_rpow_eventually (e := 4 - deltaPath / 4)
    (by unfold deltaPath; norm_num) (2 * Cd)
  obtain ⟨N₇, hN₇⟩ := lScale_rpow_eventually (e := 4) (by norm_num) (2 * Cd * D / cd)
  set N₁ : ℕ := max (max (max N₀ N₄) (max N₅ N₆)) (max N₇ 2) with hN₁
  refine ⟨(N₁ : ℝ) ^ D + 2, ?_⟩
  intro f φ N Kε hS Φ hΦ U H a
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  have hND : (N : ℝ) ^ D * (N : ℝ) ^ (-D) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  by_cases hsmall : N < N₁
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₁ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hpos]
  push Not at hsmall
  have hN₀' : N₀ ≤ N := le_trans (by simp [hN₁]) hsmall
  have hN₄' : N₄ ≤ N := le_trans (by simp [hN₁]) hsmall
  have hN₅' : N₅ ≤ N := le_trans (by simp [hN₁]) hsmall
  have hN₆' : N₆ ≤ N := le_trans (by simp [hN₁]) hsmall
  have hN₇' : N₇ ≤ N := le_trans (by simp [hN₁]) hsmall
  have hKB' : ∀ LJ' : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ' →
      (∀ z, (N : ℝ) * ∫ z', slowKernelAt φ β N a LJ' H U Ck z z'
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) ≤
        Ckb * (H * (rangeOf β).bsc N + N * H ^ 3 * etaScale β N ^ 4 *
          (rangeOf β).Vcut N H U ^ 3)) ∧
      (∀ z z', |slowKernelAt φ β N a LJ' H U Ck z z'| ≤
        Ckb * (((N : ℝ) * H * etaScale β N ^ 2)⁻¹ +
          etaScale β N ^ 2 / (rangeOf β).Sslow β N H U)) :=
    fun LJ' hs' => hKB f φ N Kε hS U H a LJ' hs'
  have hstep := slow_rows_step hP hS hθ hσ₀ hCd1 hCc hCdom hC₁ (hN₅ N hN₅') (hN₆ N hN₆')
    (fun LJ' hs' => (hKB' LJ' hs').2) (hN₀ N hN₀')
  have hglob := impulse_marks_global hP hS hΦ (D := D) hcd hCd1 hCc (hN₇ N hN₇') hKB' hstep
  have hloc := impulse_marks_local hP hS hΦ (B := B) (Cs := Cs) hΔ hCdom (harith N hN₄') hKB'
    hstep
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  calc _ ≤ initialLaw fin N ({Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          Cc / 2 * (rangeOf β).Mcal N H U < (((pd.partners Z₀ Cc U H a LJ i).filter
            (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
              Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)} ∪
      {Z₀ | ∃ LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧
        ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U < (((pd.partners Z₀ Cc U H a LJ i).filter
          (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
            Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)}) := by
        refine measure_mono ?_
        rintro Z₀ ⟨ts, hts, hbs, LJ, hscale, hats, i, hi⟩
        rcases hscale with hg | hl
        · exact Or.inr ⟨LJ, hg, i, hi⟩
        · exact Or.inl ⟨ts, hts, hbs, LJ, hl, hats, i, hi⟩
    _ ≤ _ := (measure_union_le _ _).trans ((add_le_add hloc hglob).trans (by
        rw [← ENNReal.ofReal_add hpos hpos]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : (0 : ℝ) ≤ (N₁ : ℝ) ^ D := by positivity
        nlinarith))

/-- **Very slow partners, half budget** (rev3 L1752-1771; B.5.9; probabilistic): as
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

/-- rev3 L1752-1771 (B.5.9); see `SlowPartnersHalfStatement`.  Route: as `slow_partners_excluded`
with the per-start bounds of `SlowPartnersHalfAux` (forest estimate with `u = C_c ℳ/2`).  Local
scales: `slow_local_half_fixed` at `L_J = min(H, T - a)` (the partner sets are monotone in `L_J`),
union over the starts and `eq:transfer` (`initialLaw_scale_union`).  Global scales:
`slow_global_half_fixed` under `initialLaw`, union over the `N` values of `k` and the `N` labels.
Small `N` are absorbed in the constant. -/
theorem slow_partners_half : SlowPartnersHalfStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨N₁, hloc⟩ := slow_local_half_fixed hP (B := B) (D := D + 2) hCc hB (by linarith)
  obtain ⟨N₂, hglob⟩ := slow_global_half_fixed hP hCc (D + 2)
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  set N₃ : ℕ := max (max N₁ N₂) 2 with hN₃
  refine ⟨(N₃ : ℝ) ^ D + K + 1, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  have hND : (N : ℝ) ^ D * (N : ℝ) ^ (-D) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  by_cases hsmall : N < N₃
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₃ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hpos]
  push Not at hsmall
  have hN₁ : N₁ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hsmall
  have hN₂ : N₂ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hsmall
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  set pd' : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ,
    fun _ Z => Z⟩ with hpd'
  -- local scales: transfer to the product law at the start
  set S : ℝ → ℝ → ℝ → Set (Config N) := fun U H a =>
    {Z | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ ∃ i : Fin N,
      Cc / 2 * (rangeOf β).Mcal N H U <
        (((pd'.partners Z Cc U H a LJ i).filter (fun j => pd'.VerySlow Z Cc U H a LJ j)).card : ℝ)}
    with hSdef
  have hE : ∀ U H a, (U, H, a) ∈ scaleFamily (rangeOf β) N T Δ → a ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) (S U H a) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))) := by
    intro U H a _ ha
    by_cases hex : ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ
    swap
    · have : S U H a = ∅ := by
        ext Z
        simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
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
    refine le_trans (measure_mono ?_) (hloc f φ N Kε hS hN₁ Δ U H a LJ₀ (Or.inr hl) ha hU0 hHdef
      LJ' hLJ'0 hLJ'H hLJ'T)
    rintro Z ⟨LJ, hlj, i, hi⟩
    obtain ⟨-, -, -, -, h0', hLH', hLT'⟩ := hlj
    have hLJle : LJ ≤ LJ' := le_min hLH' (by linarith)
    refine ⟨i, lt_of_lt_of_le hi ?_⟩
    rw [Nat.cast_le]
    refine Finset.card_le_card ?_
    intro j hj
    simp only [PathData.partners, PathData.IsPossiblePartner, PathData.VerySlow, Finset.mem_filter,
      Finset.mem_univ, true_and, hpd'] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [slowPossLoc, slowRelLoc]
    obtain ⟨⟨hji, h1, h2, s₀, hs₀, hss₀⟩, k, hkj, hd, s₁, hs₁, hss₁⟩ := hj
    exact ⟨hji, ⟨h1, h2, s₀, ⟨hs₀.1, hs₀.2.trans hLJle⟩, hss₀⟩, k, hkj, hd, s₁,
      ⟨hs₁.1, hs₁.2.trans hLJle⟩, hss₁⟩
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S _ hE
  have hlocal : initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        Cc / 2 * (rangeOf β).Mcal N H U <
          (((pd.partners Z₀ Cc U H a LJ i).filter
            (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)} ≤
      ENNReal.ofReal (K * (N : ℝ) ^ (-D)) := by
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
      have hee : Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N)) = 1 := by
        rw [← Real.exp_add]; simp
      have hN2' : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
      calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (Real.exp (B * pLong β κ N) *
            ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))))
          ≤ (K * (N : ℝ) ^ 2) * (Real.exp (B * pLong β κ N) *
            ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N)))) := by gcongr
        _ = K * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) *
              (Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N))) := by
            rw [hpw]; ring
        _ = K * (N : ℝ) ^ (-D) := by rw [hN2', hee]; ring
  -- global scales: directly under `initialLaw`
  set E : ℕ → Fin N → Set (Config N) := fun k i => {Z₀ |
      lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N ∧
      Cc / 2 * (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) <
        ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
          slowPoss φ β N Cc (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 T (Z₀ i) (Z₀ j) ∧
          ∃ k', k' ≠ j ∧ slowRel φ β N Cc
            ((rangeOf β).Sslow β N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k)) 1 T
              (Z₀ j) (Z₀ k'))).card : ℝ)} with hEdef
  have hcover : {Z₀ | ∃ U H a LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧
      ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
        (((pd.partners Z₀ Cc U H a LJ i).filter
          (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)} ⊆
      ⋃ k ∈ Finset.range N, ⋃ i ∈ (Finset.univ : Finset (Fin N)), E k i := by
    rintro Z₀ ⟨U, H, a, LJ, ⟨hH, ha, hLJ, ⟨k, hk⟩, hUR⟩, i, hi⟩
    subst hH ha hk hLJ
    refine Set.mem_biUnion (Finset.mem_range.2 (global_index_lt hr hN2 hUR))
      (Set.mem_biUnion (Finset.mem_univ i) ⟨hUR, ?_⟩)
    refine lt_of_lt_of_le hi (le_of_eq ?_)
    congr 2
    ext j
    simp only [PathData.partners, PathData.IsPossiblePartner, PathData.VerySlow,
      Finset.mem_filter, Finset.mem_univ, true_and, hpd, hΦ.zero, slowPoss, slowRel, and_assoc]
  have hglobal : initialLaw fin N {Z₀ | ∃ U H a LJ : ℝ,
      IsGlobalPathScale (rangeOf β) N T U H a LJ ∧ ∃ i : Fin N,
        Cc / 2 * (rangeOf β).Mcal N H U <
          (((pd.partners Z₀ Cc U H a LJ i).filter
            (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hterm : ∀ k ∈ Finset.range N, ∀ i ∈ (Finset.univ : Finset (Fin N)),
        initialLaw fin N (E k i) ≤ ENNReal.ofReal ((N : ℝ) ^ (-(D + 2))) := by
      intro k _ i _
      by_cases hUR : lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N
      · exact le_trans (measure_mono fun Z₀ hZ => hZ.2)
          (hglob f φ N Kε hS hN₂ _ ⟨k, rfl⟩ hUR i)
      · have : E k i = ∅ := by
          ext Z₀; simp only [hEdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hUR h.1
        rw [this, measure_empty]; exact bot_le
    refine (Finset.sum_le_sum fun k hk => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i hi => hterm k hk i hi)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0, Real.rpow_neg hN0.le (2 : ℝ),
      Real.rpow_two]
    field_simp
  calc _ ≤ initialLaw fin N ({Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          Cc / 2 * (rangeOf β).Mcal N H U <
            (((pd.partners Z₀ Cc U H a LJ i).filter
              (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)} ∪
        {Z₀ | ∃ U H a LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧ ∃ i : Fin N,
          Cc / 2 * (rangeOf β).Mcal N H U <
            (((pd.partners Z₀ Cc U H a LJ i).filter
              (fun j => pd.VerySlow Z₀ Cc U H a LJ j)).card : ℝ)}) := by
        refine measure_mono ?_
        rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
        rcases hscale with hg | hl
        · exact Or.inr ⟨U, H, a, LJ, hg, i, hi⟩
        · exact Or.inl ⟨ts, hts, hbs, U, H, a, LJ, hl, hats, i, hi⟩
    _ ≤ _ := (measure_union_le _ _).trans ((add_le_add hlocal hglobal).trans (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : (0 : ℝ) ≤ (N₃ : ℝ) ^ D := by positivity
        nlinarith))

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
