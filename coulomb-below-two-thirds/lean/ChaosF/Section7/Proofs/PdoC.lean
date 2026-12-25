module

public import ChaosF.Section7.Proofs.PdoA
public import ChaosF.Section7.Proofs.PdoB
public import ChaosF.Section7.OuterDefs
public import ChaosF.Section7.OuterRestartDefs

/-! # The outer path data: the restart without `J` and `P`, its marker, and the properties tested at its two ends -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

/-- The averaging interval of the outer step `jo`. -/
noncomputable def pdo_F (P : Prof) (E : Env) (Kt KR : Pos → Pos) (N : ℕ) (te : ℝ) (jo : ℕ) : Pred :=
  ⟨E, Kt, KR, P, startOf (avgLen E.T N) (jo / nAvg E.T N), endOf (avgLen E.T N) te (jo / nAvg E.T N)⟩

/-- The restart of the outer step `jo` with no excluded labels and the allowance `p`: the tests do not see `J`, `P`. -/
noncomputable def pdo_L (P : Prof) (E : Env) (N : ℕ) (te : ℝ) (jo : ℕ) : Restart N :=
  ⟨⟨startOf (outerLen E.T N) jo, endOf (outerLen E.T N) te jo, sch1 N, scd1 N, ∅, likelihoodScale N⟩,
    endOf (avgLen E.T N) te (jo / nAvg E.T N), scTau N, hMark N, outMark P N (endOf (outerLen E.T N) te jo)⟩

theorem pdo_mark_ok (P : Prof) (hP : P.Ok) (a b : ℝ) (N : ℕ) (hN : 2 ≤ N) (hab : a ≤ b) (hlen : b - a ≤ sch1 N) :
    (∀ t, outMark P N b t ∈ Icc (0:ℝ) 1) ∧ (∀ t ∈ Icc a b, outMark P N b t = 1) ∧
      (∀ t, t < a - 3 * hMark N ∨ b + 3 * hMark N < t → outMark P N b t = 0) ∧ Measurable (outMark P N b) := by
  obtain ⟨⟨K, hK⟩, h01, h1, h0⟩ := hP.φm
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsh : sch1 N ≤ hMark N := by
    have : 1 ≤ powScale 15295 N := by
      unfold powScale
      exact Real.one_le_rpow hn1 (by norm_num [eta])
    exact le_mul_of_one_le_left (by unfold sch1 powScale; positivity) this
  have hM : 0 < hMark N := by unfold hMark sch1 powScale; positivity
  refine ⟨fun t => h01 _, fun t ht => h1 _ ?_, fun t ht => h0 _ ?_, ?_⟩
  · rw [abs_div, abs_of_pos hM, div_le_one hM, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [abs_div, abs_of_pos hM, le_div_iff₀ hM, le_abs]
    rcases ht with ht | ht
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · unfold outMark
    exact hK.continuous.measurable.comp ((measurable_id.sub_const b).div_const _)

/-- The restart of the outer step `jo`, with the set `J` (the body of `outerRe`, which is in a node file). -/
noncomputable def pdo_re {N : ℕ} (P : Prof) (R : Run N) (E : Env) (Kt KR : Pos → Pos) (Z : ℝ → Config N) (te : ℝ) (J : Finset (Fin N)) (jo : ℕ) : Pred × Restart N :=
  let I := outStep R E Z te J jo
  (⟨E, Kt, KR, P, startOf (avgLen E.T N) (jo / nAvg E.T N), endOf (avgLen E.T N) te (jo / nAvg E.T N)⟩, ⟨I, endOf (avgLen E.T N) te (jo / nAvg E.T N), scTau N, hMark N, outMark P N I.b⟩)

/-- The statement of `hat_tests` for the coarse marks and offsets. -/
def pdo_HatQ (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (κ Λ₀ Λ Λ₁ c B : ℝ) (Zh : Config N) (ξ : Fin N → Pos) : Prop :=
  let Z := shift Zh ξ
  let y := fun i j t => ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  ∀ S₀ : Finset (Fin N), L.I.Prices F.E false Λ₀ S₀ Z → (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Λ₀) → RList F L false Z Λ₀ S₀ →
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧ ∀ S ⊆ S₀ \ O, ArrTests F L χ false Z y κ Λ Λ₁ c S₀ S ∧ OutTests F L χ false Z y κ Λ c S₀ S

/-- The statement of `signed_sum` for the coarse marks and offsets. -/
def pdo_SgnQ (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (A : ℝ) (mc : ℕ) (B c K : ℝ) (Zh : Config N) (ξ : Fin N → Pos) : Prop :=
  ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ B ∧ S ⊆ F.canon L.I.a (shift Zh ξ) A mc ∧
    |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (shift Zh ξ) i j| ≤ tiny L c ∧
    ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L χ Zh (shift Zh ξ) i j| ≤ K

end ChaosF.Proofs
