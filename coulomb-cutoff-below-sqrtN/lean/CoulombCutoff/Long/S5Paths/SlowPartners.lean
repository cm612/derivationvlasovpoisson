module

public import CoulombCutoff.Long.S5Paths.LowMid
public import CoulombCutoff.Long.S5Paths.SlowPartnersAux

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
`slow_kernel_bounds`, `impulseEvent`, `impulse_below_V_fixed` (leaf), `impulse_below_V`.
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
  sorry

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

/-- rev3 L1748-1750, L1752-1771 (B.5.9), leaf for the global scales; see
`SlowPartnersGlobalStatement` (risk M). -/
theorem slow_partners_global : SlowPartnersGlobalStatement := by
  sorry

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

/-- rev3 L1790-1798 (B.5.9), leaf; see `ImpulseBelowVFixedStatement` (risk H). -/
theorem impulse_below_V_fixed : ImpulseBelowVFixedStatement := by
  sorry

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
