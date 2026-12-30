module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvGainAll
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFixedC1
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpJetBootstrap
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpAssembly
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpMarginalUniform

/-!
# The all-order jet bootstrap step for the non-Gaussian fixed field

We close the induction step `JetH unitW 0 m E → JetH unitW 0 (m + 1) E` for a
self-consistent fixed field `E = spExpFieldMap α τ E`.  The proof combines

* the exponential-weight phase jets of `spExpTransDens E` (`SPExpJetBootstrap`),
* the uniform marginal jets (`SPExpMarginalUniform`),
* the all-order convolution-gain theorem (`SPExpConvJet`),
* and `jetH_of_uniform`.

The fixed-point identity is a necessary hypothesis: without it an arbitrary
bounded Lipschitz `C^m` field with the stated bounds need not be `C^{m+1}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

set_option maxHeartbeats 700000 in
/-- **The induction step of the all-order jet bootstrap**, for a fixed field of
`spExpFieldMap`.  The fixed-point identity `hfix` is essential. -/
theorem spExp_jet_step (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    {E : ℝ → Pos → Pos}
    (hbound : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2)
    (hlip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖)
    (hcont : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hfix : ∀ (t : ℝ) (x : Pos), E t x = spExpFieldMap α (spExpTau α hα hα2) E t x)
    {m : ℕ} (hm : 1 ≤ m)
    (hEjet : JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    JetH unitW 0 (m + 1) Pos (fun t : ℝ => fun x : Pos => E t x) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spExpConsts_spec α hα hα2
  set τ : ℝ := spExpTau α hα hα2
  -- phase jets of the transported density
  let f : Set.Icc (0 : ℝ) τ → Phase → ℝ := fun i z => spExpTransDens E i.val z
  have hFjet : JetH (expW (1 / 6 : ℝ) : Phase → ℝ) 0 m ℝ f := by
    have h := spExpTransDens_jet_exp (E := E) (M := spExpM α hα hα2)
      (L := spExpL α hα hα2) (τ := spExpTau α hα hα2)
      hL0 hcont hlip hbound hτpos.le hτ1 hMτ hm hEjet
    simpa [f, τ] using h
  obtain ⟨hFcd, hFbd, hFjoint, -⟩ := jet_to_contDiff (m := m) hFjet
  -- uniform exponential bound for all phase jets, including order `0`
  have hF0bound : ∃ K : ℝ, ∀ (i : Set.Icc (0 : ℝ) τ) (z : Phase),
      ‖iteratedFDeriv ℝ 0 (f i) z‖ ≤ K * Real.exp (-(1 / 6 : ℝ) * ‖z‖) := by
    let Zinv : ℝ := (∫ w : Phase, spExpRaw w)⁻¹
    have hZinv0 : 0 ≤ Zinv := (inv_pos.mpr spExpRaw_integral_pos).le
    refine ⟨Zinv, fun i z => ?_⟩
    have hpt := spExp_transDens_point_bound (E := E) (M := spExpM α hα hα2)
      (L := spExpL α hα hα2) (τ := spExpTau α hα hα2)
      hL0 hcont hlip hbound hτ1 hMτ i.2.1 i.2.2 z
    have hnn : 0 ≤ f i z := by
      unfold f spExpTransDens spExpDatum spExpRaw
      exact mul_nonneg hZinv0 (spExpRaw_pos _).le
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hnn]
    refine hpt.trans ?_
    apply mul_le_mul_of_nonneg_left _ hZinv0
    apply Real.exp_le_exp.mpr
    have hjb : ‖z‖ ≤ japaneseBracket z := norm_le_japaneseBracket z
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  obtain ⟨K0, hK0⟩ := hF0bound
  obtain ⟨K1, hK1⟩ := hFbd
  let Kc : ℝ := max K0 (max K1 0)
  have hK0le : K0 ≤ Kc := le_max_left _ _
  have hK1le : K1 ≤ Kc := le_trans (le_max_left K1 0) (le_max_right K0 (max K1 0))
  have hKc0 : 0 ≤ Kc := le_trans (le_max_right K1 0) (le_max_right K0 (max K1 0))
  have hFdec : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ j ≤ m,
      ∀ (i : Set.Icc (0 : ℝ) τ) (z : Phase),
        ‖iteratedFDeriv ℝ j (f i) z‖ ≤ C * Real.exp (-(c * ‖z‖)) := by
    refine ⟨Kc, 1 / 6, hKc0, by norm_num, fun j hj i z => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : ‖iteratedFDeriv ℝ 0 (f i) z‖ ≤
          K0 * Real.exp (-(1 / 6 : ℝ) * ‖z‖) := hK0 i z
      have heq : Real.exp (-(1 / 6 : ℝ) * ‖z‖) = Real.exp (-((1 / 6 : ℝ) * ‖z‖)) := by
        congr 1; ring
      calc ‖iteratedFDeriv ℝ 0 (f i) z‖
          ≤ K0 * Real.exp (-(1 / 6 : ℝ) * ‖z‖) := h1
        _ = K0 * Real.exp (-((1 / 6 : ℝ) * ‖z‖)) := by rw [heq]
        _ ≤ Kc * Real.exp (-((1 / 6 : ℝ) * ‖z‖)) :=
            mul_le_mul_of_nonneg_right hK0le (Real.exp_pos _).le
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have h := hK1 i z j hj1 hj
      have hexp : expW (V := Phase) (1 / 6 : ℝ) z =
          Real.exp (-((1 / 6 : ℝ) * ‖z‖)) := by
        simp only [expW]; congr 1; ring
      calc ‖iteratedFDeriv ℝ j (f i) z‖
          ≤ K1 * expW (V := Phase) (1 / 6 : ℝ) z := h
        _ = K1 * Real.exp (-((1 / 6 : ℝ) * ‖z‖)) := by rw [hexp]
        _ ≤ Kc * Real.exp (-((1 / 6 : ℝ) * ‖z‖)) :=
            mul_le_mul_of_nonneg_right hK1le (Real.exp_pos _).le
  -- uniform marginal jets of `spExpTransDens E`
  obtain ⟨hρcd, hρformula, hρdec, hρjoint⟩ :=
    marginal_jets_uniform (m := m) (f := f) hFcd hFdec hFjoint
  -- unclamp the time variable to all of `ℝ`
  let timeProj : ℝ → Set.Icc (0 : ℝ) τ := fun t => ⟨spClamp τ t, spClamp_mem hτpos.le t⟩
  have htimeProj : Continuous timeProj :=
    Continuous.subtype_mk (continuous_spClamp τ) _
  let ρbar : ℝ → Pos → ℝ := fun t y => ∫ v : Pos, f (timeProj t) (y, v)
  have hρbar_cd : ∀ t : ℝ, ContDiff ℝ m (ρbar t) := fun t => hρcd (timeProj t)
  obtain ⟨Cρ, cρ, hCρ0, hcρ, hρd⟩ := hρdec
  have hρbar_dec : ∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (t : ℝ) (y : Pos), ‖iteratedFDeriv ℝ j (ρbar t) y‖ ≤ C * Real.exp (-(c * ‖y‖)) := by
    intro j hj
    exact ⟨Cρ, cρ, hCρ0, hcρ, fun t y => hρd j hj (timeProj t) y⟩
  have hρbar_joint : ∀ j ≤ m, Continuous (fun p : ℝ × Pos =>
      iteratedFDeriv ℝ j (ρbar p.1) p.2) := by
    intro j hj
    have hcomp := (hρjoint j hj).comp
      (f := fun p : ℝ × Pos => (timeProj p.1, p.2))
      ((htimeProj.comp continuous_fst).prodMk continuous_snd)
    simpa [Function.comp_def, ρbar] using hcomp
  -- all-order convolution jets of the unclamped marginals
  obtain ⟨hspcd, hspbound, hspjoint⟩ :=
    spConv_jets_uniform (ι := ℝ) (m := m) (ρ := ρbar) hα hα2
      hρbar_cd hρbar_dec hρbar_joint
  -- the fixed point makes the field equal to the convolution of its marginal
  have hEeq : ∀ (t : ℝ) (x : Pos), E t x = spConv α (ρbar t) x := by
    intro t x
    rw [hfix t x]
    simp only [spExpFieldMap, rieszField, spConv, ρbar, spatialDensity, f, timeProj]
  -- transfer the jet data from `spConv α (ρbar t)` to `E t`
  have hEcd : ∀ t : ℝ, ContDiff ℝ (m + 1) (E t) := by
    intro t
    have hfun : E t = spConv α (ρbar t) := funext (hEeq t)
    rw [hfun]
    exact hspcd t
  obtain ⟨Ksp, hKsp0, hKsp⟩ := hspbound
  have hEbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ m + 1, ∀ (t : ℝ) (x : Pos),
      ‖iteratedFDeriv ℝ j (E t) x‖ ≤ K := by
    refine ⟨Ksp, hKsp0, fun j hj t x => ?_⟩
    have hfun : E t = spConv α (ρbar t) := funext (hEeq t)
    rw [hfun]
    exact hKsp j hj t x
  have hEjoint : ∀ j ≤ m + 1, Continuous (fun p : ℝ × Pos =>
      iteratedFDeriv ℝ j (E p.1) p.2) := by
    intro j hj
    refine (hspjoint j hj).congr fun p => ?_
    have hfun : E p.1 = spConv α (ρbar p.1) := funext (hEeq p.1)
    rw [hfun]
  exact jetH_of_uniform (m := m + 1) (g := fun t : ℝ => fun x : Pos => E t x)
    hEcd hEbound hEjoint


/-- Conditional assembly: a single induction step for a field gives all
orders. -/
theorem spExp_spFieldJetAll_of_step {E : ℝ → Pos → Pos}
    (hstep : ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x) →
      JetH unitW 0 (m + 1) Pos (fun t : ℝ => fun x : Pos => E t x))
    (h1 : JetH unitW 0 1 Pos (fun t : ℝ => fun x : Pos => E t x)) :
    SpExpFieldJetAll E := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h1
    · exact hstep k hk (ih hk)

/-- **All-order spatial jets of the fixed field** of `spExpFieldMap`. -/
theorem spExp_fixedField_spFieldJetAll (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spExpFieldMap α (spExpTau α hα hα2) E t x) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spExpTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spExpTransDens E) t x) ∧
      SpExpFieldJetAll E := by
  obtain ⟨E, hb, hl, hc, hfix, hself, h1⟩ := spExp_exists_fixedField_C1 α hα hα2
  refine ⟨E, hb, hl, hc, hfix, hself, ?_⟩
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h1
    · exact spExp_jet_step α hα hα2 hb hl hc hfix (m := k) hk (ih hk)

end RieszChaos.I1
