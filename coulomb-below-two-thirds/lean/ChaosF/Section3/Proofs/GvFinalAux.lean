module

public import ChaosF.Section3.Proofs.GvTreeMap

/-! # Part F, Section 3: uniform near-freeness of the tree vertices (helper of `group_visit_mean`)

`gm_nearfree` gives a constant depending on the tree data.  Here the constant is explicit:
`gzB C₀ k` is the `k`-fold iterate of `gmC3 C₀` from `0`; it is monotone in `k`, and the vertex `i` of a tree
with `n` edges is near-free in its root with the constant `gzB C₀ n`, whatever the edge maps, the times `s`,
the parent map `parent` (with `parent u ≤ u`), the scale `H ∈ [0,1]` and the increments `w`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The explicit constants of the vertex recursion: `gzB C₀ 0 = 0` and `gzB C₀ (k+1) = gmC3 C₀ (gzB C₀ k)`. -/
noncomputable def gzB (C₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => gmC3 C₀ (gzB C₀ k)

lemma gzB_nonneg (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (k : ℕ) : 0 ≤ gzB C₀ k := by
  induction k with
  | zero => simp [gzB]
  | succ k ih => exact gmC_nonneg C₀ _ hC₀ ih

/-- `gmC3 C₀` is monotone in its argument, for `C₀ ≥ 0`. -/
lemma gz_gmC3_mono (C₀ : ℝ) (hC₀ : 0 ≤ C₀) {a b : ℝ} (h : a ≤ b) : gmC3 C₀ a ≤ gmC3 C₀ b := by
  have h1 : gmC1 C₀ a ≤ gmC1 C₀ b := by
    unfold gmC1
    nlinarith [mul_nonneg hC₀ (sub_nonneg.2 h)]
  have h2 : gmC2 C₀ a ≤ gmC2 C₀ b := by
    unfold gmC2
    nlinarith [h1]
  unfold gmC3
  nlinarith [mul_nonneg hC₀ (sub_nonneg.2 h2), h2]

lemma gzB_mono (C₀ : ℝ) (hC₀ : 0 ≤ C₀) : Monotone (gzB C₀) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero =>
    simp only [gzB]
    exact gmC_nonneg C₀ 0 hC₀ le_rfl
  | succ k ih =>
    show gmC3 C₀ (gzB C₀ k) ≤ gmC3 C₀ (gzB C₀ (k + 1))
    exact gz_gmC3_mono C₀ hC₀ ih

/-- The vertex `i` of the tree is near-free in its root with the explicit constant `gzB C₀ i`. -/
lemma gz_tree_nearfree (n : ℕ) (H C₀ : ℝ) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hC₀ : 0 ≤ C₀)
    (Fl : Fin n → (Phase ≃ᵐ Phase)) (s : Fin n → ℝ) (hs : ∀ u, 0 ≤ s u ∧ s u ≤ 3 * H)
    (hF : ∀ u, NearFree H (s u) C₀ (Fl u)) (hFi : ∀ u, NearFree H (-(s u)) C₀ (Fl u).symm)
    (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1) :
    ∀ m : ℕ, ∀ i : Fin (n + 1), i.val = m → ∀ w : Fin n → Phase,
      NearFree H 0 (gzB C₀ m) (fun z => gmTree n Fl parent (z, w) i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi w
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · have hm : m = 0 := by rw [← hi, h0]
      subst hm
      have hi0 : i = 0 := Fin.ext (by simp [h0])
      subst hi0
      have hfun : (fun z => gmTree n Fl parent (z, w) 0) = fun z => z :=
        funext fun z => gm_tree_zero n Fl parent (z, w)
      rw [hfun]
      intro z z'
      simp [gzB]
    · obtain ⟨u, hu⟩ : ∃ u, i.val = u + 1 := ⟨i.val - 1, by omega⟩
      have hun : u < n := by have := i.isLt; omega
      obtain ⟨v, hv⟩ : ∃ v : Fin n, v.val = u := ⟨⟨u, hun⟩, rfl⟩
      have hi' : i = v.succ := Fin.ext (by simp [Fin.val_succ, hu, hv])
      have hpv : (parent v).val < v.val + 1 := hpar v
      have hpu : (parent v).val < m := by omega
      have hcp := ih (parent v).val hpu (parent v) rfl w
      have hle : gzB C₀ (parent v).val ≤ gzB C₀ u :=
        gzB_mono C₀ hC₀ (by omega)
      have hm : m = u + 1 := by omega
      subst hi'
      have hfun : (fun z => gmTree n Fl parent (z, w) v.succ) =
          fun z => (Fl v).symm ((Fl v) (gmTree n Fl parent (z, w) (parent v)) + w v) :=
        funext fun z => gm_tree_succ n Fl parent hpar (z, w) v
      rw [hfun]
      have hstep := gm_step_nearfree H C₀ (s v) (Fl v) (Fl v).symm (w v)
        (fun z => gmTree n Fl parent (z, w) (parent v)) (gzB C₀ (parent v).val) hH0 hH1
        (gzB_nonneg C₀ hC₀ _) hC₀ (hs v).1 (hs v).2 hcp (hF v) (hFi v)
      have hmono := gm_nearfree_mono H 0 (gmC3 C₀ (gzB C₀ (parent v).val)) (gzB C₀ (u + 1)) _ hH0
        (by
          show gmC3 C₀ (gzB C₀ (parent v).val) ≤ gmC3 C₀ (gzB C₀ u)
          exact gz_gmC3_mono C₀ hC₀ hle) hstep
      rw [hm]
      exact hmono

/-- **Uniform near-freeness of the tree vertices.** For fixed `n` and `C₀`, one constant serves all scales `H ∈ [0,1]`,
all edge maps `Fl` with near-free edges and their inverses, all times `s u ∈ [0,3H]`, all trees (parent maps), all increments `w`. -/
theorem gm_nearfree_unif (n : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (s : Fin n → ℝ) (parent : Fin n → Fin (n + 1)),
      0 ≤ H → H ≤ 1 → (∀ u : Fin n, (parent u).val < u.val + 1) → (∀ u, 0 ≤ s u ∧ s u ≤ 3 * H) →
      (∀ u, NearFree H (s u) C₀ (Fl u)) → (∀ u, NearFree H (-(s u)) C₀ (Fl u).symm) →
      ∀ (w : Fin n → Phase) (i : Fin (n + 1)), NearFree H 0 C (fun z => gmTree n Fl parent (z, w) i) := by
  refine ⟨gzB C₀ n, gzB_nonneg C₀ hC₀ n, fun H Fl s parent hH0 hH1 hpar hs hF hFi w i => ?_⟩
  have hle : gzB C₀ i.val ≤ gzB C₀ n := gzB_mono C₀ hC₀ (Nat.lt_succ_iff.mp i.isLt)
  exact gm_nearfree_mono H 0 (gzB C₀ i.val) (gzB C₀ n) _ hH0 hle
    (gz_tree_nearfree n H C₀ hH0 hH1 hC₀ Fl s hs hF hFi parent hpar i.val i rfl w)

end ChaosF.Proofs

end
