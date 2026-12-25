module
public import Mathlib.Tactic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace RepulsiveChaos
open Set

/-- (FC2) Abstract chain: with `h ≥ h₀ > 0` and `a < b` the iteration `t_{k+1} = min b (t_k + h(t_k)/64)` from `a` reaches `b`
after finitely many steps, strictly increasing until then, with `m ≥ 2`. -/
theorem chain_exists (a b h₀ : ℝ) (h : ℝ → ℝ) (hab : a < b) (h0 : 0 < h₀) (hh : ∀ t, h₀ ≤ h t) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ t : ℕ → ℝ, t 0 = a ∧ t (m - 1) = b ∧
      ∀ r, r + 1 < m → t (r + 1) = min b (t r + h (t r) / 64) ∧ t r < t (r + 1) := by
  obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → ℝ, f 0 = a ∧ ∀ k, f (k + 1) = min b (f k + h (f k) / 64) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℝ) a (fun _ x => min b (x + h x / 64)) k, rfl,
      fun k => rfl⟩
  have hδ : 0 < h₀ / 64 := div_pos h0 (by norm_num)
  have hle : ∀ k, f k ≤ b := by
    intro k
    induction k with
    | zero => rw [hf0]; exact hab.le
    | succ k _ => rw [hfs]; exact min_le_left _ _
  have hlow : ∀ k : ℕ, min b (a + k * (h₀ / 64)) ≤ f k := by
    intro k
    induction k with
    | zero => rw [hf0]; simp [hab.le]
    | succ k ih =>
      rw [hfs]
      have hk := hh (f k)
      have key : min b (a + ((k + 1 : ℕ) : ℝ) * (h₀ / 64)) ≤ min b (a + k * (h₀ / 64)) + h₀ / 64 := by
        rcases le_total (a + k * (h₀ / 64)) b with h1 | h1
        · rw [min_eq_right h1]
          have e : a + ((k + 1 : ℕ) : ℝ) * (h₀ / 64) = a + k * (h₀ / 64) + h₀ / 64 := by
            push_cast; ring
          rw [e]
          exact min_le_right _ _
        · rw [min_eq_left h1]
          exact (min_le_left _ _).trans (by linarith)
      apply le_min
      · exact min_le_left _ _
      · have h2 : min b (a + ((k + 1 : ℕ) : ℝ) * (h₀ / 64)) ≤ f k + h (f k) / 64 :=
          key.trans (by linarith [ih, hk])
        exact h2
  have hex : ∃ k, f k = b := by
    obtain ⟨k0, hk0⟩ := exists_nat_gt ((b - a) / (h₀ / 64))
    refine ⟨k0, ?_⟩
    have h1 : b ≤ a + k0 * (h₀ / 64) := by
      have := (div_lt_iff₀ hδ).1 hk0
      linarith
    have := hlow k0
    rw [min_eq_left h1] at this
    exact le_antisymm (hle k0) this
  classical
  obtain ⟨K, hK, hmin⟩ : ∃ K, f K = b ∧ ∀ r < K, f r ≠ b :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  have hK0 : K ≠ 0 := by
    intro h0'
    have := hK
    rw [h0', hf0] at this
    linarith
  refine ⟨K + 1, by omega, f, hf0, by simpa using hK, ?_⟩
  intro r hr
  have hrb : f r < b := lt_of_le_of_ne (hle r) (hmin r (by omega))
  refine ⟨hfs r, ?_⟩
  rw [hfs r]
  have hpos : 0 < h (f r) / 64 := by
    have := hh (f r)
    exact div_pos (by linarith) (by norm_num)
  exact lt_min hrb (by linarith)

/-- Consecutive strict increase along an index range gives strict increase on the range. -/
theorem strict_of_succ (m : ℕ) (t : ℕ → ℝ) (h : ∀ r, r + 1 < m → t r < t (r + 1)) :
    ∀ r r', r < r' → r' < m → t r < t r' := by
  intro r r' hlt hr'
  induction r' with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
    · have h1 := ih hlt' (by omega)
      have h2 := h k (by omega)
      linarith
    · subst heq
      exact h r (by omega)

/-- (GT1) Height ratio along a step: `f` 1-Lipschitz, `0 ≤ t' - t ≤ f t / 64` gives `63 f t/64 ≤ f t' ≤ 65 f t/64`. -/
theorem lip_height_ratio {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {t t' : ℝ} (hf0 : 0 ≤ f t) (ht : t ≤ t')
    (hstep : t' - t ≤ f t / 64) : 63 * f t / 64 ≤ f t' ∧ f t' ≤ 65 * f t / 64 := by
  have hd := hf.dist_le_mul t t'
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le] at hd
  rw [abs_of_nonpos (by linarith)] at hd
  constructor
  · linarith [hd.1]
  · linarith [hd.2]

/-- (GT3) A finite union of closed intervals, each containing a fixed nonempty `[A,B]`, is `[inf, sup]`. -/
theorem union_Icc_eq {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (c r : ι → ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hr : ∀ k ∈ S, 0 ≤ r k) (hA : ∀ k ∈ S, c k - r k ≤ A) (hB : ∀ k ∈ S, B ≤ c k + r k) :
    (⋃ k ∈ S, Icc (c k - r k) (c k + r k)) =
      Icc (S.inf' hS (fun k => c k - r k)) (S.sup' hS (fun k => c k + r k)) := by
  ext x
  simp only [mem_iUnion, mem_Icc, exists_prop]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨(S.inf'_le (fun k => c k - r k) hk).trans h1,
      h2.trans (S.le_sup' (fun k => c k + r k) hk)⟩
  · rintro ⟨h1, h2⟩
    rcases le_total x B with hxB | hBx
    · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hS (fun k => c k - r k)
      exact ⟨k, hk, hkeq ▸ h1, hxB.trans (hB k hk)⟩
    · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hS (fun k => c k + r k)
      exact ⟨k, hk, (hA k hk).trans (hAB.trans hBx), hkeq ▸ h2⟩

/-- (GT6) The geometric inequality of the extreme tent. -/
theorem depth_geometry {aG bG a b ts u s U : ℝ} (hU : 0 < U) (ha : a ≤ ts - 3 * U / 4) (hb : b ≤ ts + 3 * U)
    (hbG : b = bG) (haG : aG ≤ a) (hs : ts ≤ s) (hsu : s ≤ u) (hub : u ≤ bG) (hab : a ≤ s) (hsb : s ≤ b) :
    |s - u| + min (u - aG) (bG - u) ≤ 4 * min (s - a) (b - s) := by
  have habs : |s - u| = u - s := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hmin : min (u - aG) (bG - u) ≤ b - u := by
    rw [← hbG]
    exact min_le_right _ _
  have hL : |s - u| + min (u - aG) (bG - u) ≤ b - s := by
    rw [habs]
    linarith
  rcases le_total (s - a) (b - s) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- (GM1c) Continuity bootstrap: `g` continuous on `[t0,t1]`, `g t0 ≤ C0`, and `g ≤ R0` on `[t0,u]` implies `g u ≤ C0 + 1`;
with `C0 + 1 < R0` the bound `g ≤ C0 + 1` holds on all of `[t0,t1]`. (First-exit argument.) -/
theorem continuity_bootstrap {t0 t1 C0 R0 : ℝ} (g : ℝ → ℝ) (hg : ContinuousOn g (Icc t0 t1)) (h0 : g t0 ≤ C0)
    (hR : C0 + 1 < R0) (hstep : ∀ u ∈ Icc t0 t1, (∀ x ∈ Icc t0 u, g x ≤ R0) → g u ≤ C0 + 1) :
    ∀ u ∈ Icc t0 t1, g u ≤ C0 + 1 := by
  intro u0 hu0
  have ht01 : t0 ≤ t1 := hu0.1.trans hu0.2
  set V : Set ℝ := {v | v ∈ Icc t0 t1 ∧ ∀ x ∈ Icc t0 v, g x ≤ R0} with hVdef
  have hV0 : t0 ∈ V := by
    refine ⟨⟨le_rfl, ht01⟩, fun x hx => ?_⟩
    obtain rfl : x = t0 := le_antisymm hx.2 hx.1
    linarith
  have hbdd : BddAbove V := ⟨t1, fun v hv => hv.1.2⟩
  have hVne : V.Nonempty := ⟨t0, hV0⟩
  set σ := sSup V with hσdef
  have hσ1 : σ ∈ Icc t0 t1 :=
    ⟨le_csSup hbdd hV0, csSup_le hVne (fun v hv => hv.1.2)⟩
  have hA : ∀ x ∈ Ico t0 σ, g x ≤ R0 := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hVne hx.2
    exact hv.2 x ⟨hx.1, hxv.le⟩
  have hB : g σ ≤ R0 := by
    rcases eq_or_lt_of_le hσ1.1 with h | h
    · rw [← h]
      linarith
    · exact ContinuousWithinAt.closure_le (x := σ) (s := Ico t0 σ)
        (by rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩)
        ((hg σ hσ1).mono (fun y hy => ⟨hy.1, hy.2.le.trans hσ1.2⟩)) continuousWithinAt_const
        (fun y hy => hA y hy)
  have hall : σ ∈ V := by
    refine ⟨hσ1, fun x hx => ?_⟩
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · exact hA x ⟨hx.1, hlt⟩
    · rw [heq]
      exact hB
  have hσt1 : σ = t1 := by
    by_contra hne
    have hlt : σ < t1 := lt_of_le_of_ne hσ1.2 hne
    have hgσ : g σ ≤ C0 + 1 := hstep σ hσ1 (fun x hx => hall.2 x hx)
    have hεpos : 0 < R0 - g σ := by linarith
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg σ hσ1) (R0 - g σ) hεpos
    have hvσ : σ < min t1 (σ + δ / 2) := lt_min hlt (by linarith)
    have hvV : min t1 (σ + δ / 2) ∈ V := by
      refine ⟨⟨hσ1.1.trans hvσ.le, min_le_left _ _⟩, fun x hx => ?_⟩
      rcases lt_or_ge x σ with hxs | hxs
      · exact hA x ⟨hx.1, hxs⟩
      · have hxv : x ≤ σ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        have hdist : dist x σ < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hxI : x ∈ Icc t0 t1 := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
        have hd := hδg hxI hdist
        rw [Real.dist_eq] at hd
        have hd' := (abs_lt.1 hd).2
        linarith
    have hle := le_csSup hbdd hvV
    linarith
  exact hstep u0 hu0 (fun x hx => hall.2 x ⟨hx.1, hx.2.trans (hu0.2.trans hσt1.ge)⟩)

end RepulsiveChaos
