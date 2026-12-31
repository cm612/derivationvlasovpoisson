module

public import RieszChaos.ProofsB.Cut.NineTotal
public import RieszChaos.ProofsB.Cut.SymbolMidSlow
public import RieszChaos.ProofsB.Cut.SymbolExtension

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

noncomputable def cut_nine_symbol_source (T : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (R : ℕ → ℝ) (z : ℝ) (N : ℕ) :=
  cut_mid_Q T f (mthree_truncated_symbol χ (R N) a) χ ((expScalesCoulomb z).r N)

def cut_nine_symbol_rows : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, BaseProfile 2 T f → UniformPolynomialLogDerivativeBounds T f →
    ∀ a, UniformPolynomialSymbolBounds T a → ∀ χ, SmoothCutoff χ →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
    ∀ R : ℕ → ℝ, cut_symbol_slow T a χ R →
    ∃ D : CutTrial, D.T = T ∧ D.S = S ∧ (∀ N, D.F N = f) ∧
      cut_nine_input D (cut_nine_symbol_source T f a χ R)

def cut_nine_symbol_estimate (T : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (R : ℕ → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (P : ℝ → (N : ℕ) → ConfigObservable N) : Prop :=
    let K := Icc (95 / 1000 : ℝ) (5457 / 10000)
    let sc := expScalesCoulomb
    (∀ z ∈ K, ∀ N, SmoothSymmetricCorrection T (S N) (P z N)) ∧
    (∀ z ∈ K, ∀ N s, s ∈ Icc 0 T →
      MicroIntegrable T f (S N) (P z N) (cut_mid_Q T f (mthree_truncated_symbol χ (R N) a) χ ((sc z).r N)) s) ∧
    (∃ B : ℝ → ℕ → ℝ, (∀ z ∈ K, ∀ N s, s ∈ Icc 0 T → ∀ Z, |P z N s Z| ≤ B z N) ∧
      ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
    UniformShellTimeStarBound K T (fun z N s => configL1Norm f s (P z N s))
      (fun z N => Real.sqrt ((sc z).h N) + (sc z).L N * (sc z).H N) ∧
    (∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
      (fun z N s => midResidualL1 T f (S N) (P z N) (cut_mid_Q T f (mthree_truncated_symbol χ (R N) a) χ ((sc z).r N)) s)
      (fun z N => (sc z).h N ^ (-(1 : ℝ)/2) + (N : ℝ)^(-σ) * (sc z).H N))

noncomputable def cut_nine_select (T : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (R : ℕ → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N) :
    ℝ → (N : ℕ) → ConfigObservable N := by
  classical
  exact if h : ∃ P, cut_nine_symbol_estimate T f a χ R S P then Classical.choose h
    else fun _ _ _ _ => 0

theorem cut_nine_select_estimate {T : ℝ} {f : ℝ → Phase → ℝ} {a : ℝ → Phase → Pos}
    {χ : ℝ → ℝ} {R : ℕ → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (D : CutTrial) (ht : D.T = T) (hs : D.S = S) (hf : ∀ N, D.F N = f)
    (H : cut_nine_input D (cut_nine_symbol_source T f a χ R)) :
    cut_nine_symbol_estimate T f a χ R S (cut_nine_select T f a χ R S) := by
  have h : ∃ P, cut_nine_symbol_estimate T f a χ R S P := by
    obtain ⟨P,hp,hi,hb,hfirst,σ,hσ,he⟩ := cut_nine_total D _ H
    simp only [ht,hs,hf,cut_nine_symbol_source] at hp hi hb hfirst he
    have hd (z : ℝ) : (expScalesCoulomb z).d = 0 := rfl
    simp only [hd,Real.rpow_zero,mul_one] at hfirst he
    exact ⟨P,hp,hi,hb,hfirst,σ,hσ,he⟩
  unfold cut_nine_select
  rw [dif_pos h]
  exact h.choose_spec

/-- The extension uses the fixed reference pair only beyond the observed interval.
It implements the order of quantifiers in the frozen statement. -/
theorem cut_nine_symbol_close (h : cut_nine_symbol_rows) : cut_symbol_mid_truncated := by
  apply cut_symbol_mid_of_slow
  intro T f hf hp a ha χ hχ S hS K sc R hR
  obtain ⟨D,ht,hs,hf',H⟩ := h hf hp a ha χ hχ S hS R hR
  let L := fun (z : ℝ) (N : ℕ) s => s + max ((sc z).h N / 4) ((sc z).L N)
  let P : ℝ → (N : ℕ) → SymbolCorrectionFamily N := fun z N g b s =>
    cut_nine_select T (cut_symbol_complete f g (L z N s))
      (cut_symbol_complete a b (L z N s)) χ R S z N s
  have hself (z N) : P z N f a = cut_nine_select T f a χ R S z N := by
    funext s
    simp only [P,cut_symbol_complete_self]
  obtain ⟨hsm,hi,hb,hfirst,he⟩ := cut_nine_select_estimate D ht hs hf' H
  refine ⟨P,?_,?_,?_,?_,?_,?_⟩
  · simp only [hself]
    exact hsm
  · simp only [hself]
    exact hi
  · simp only [hself]
    exact hb
  · simp only [hself]
    exact hfirst
  · simp only [hself]
    exact he
  · intro z hz N s hS g b hg hb
    rw [hself]
    unfold P
    rw [cut_symbol_complete_eq le_rfl hg,cut_symbol_complete_eq le_rfl hb]

end RieszChaos.ProofsB
