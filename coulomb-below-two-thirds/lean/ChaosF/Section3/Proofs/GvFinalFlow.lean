module

public import ChaosF.Section3.Proofs.GvFinalAux
public import ChaosF.Section3.Proofs.GvFinalMeas
public import ChaosF.Section3.Proofs.GvLinkCover

/-! # Part F, Section 3: the flows of the tree edges (helper of `group_visit_mean`)

The edge maps of a tree are the reference flows `φ (t₀ + s) t₀` at the mesh times `s ∈ [0, 3H]`, with `H = sc eH N`.
They are measure-preserving equivalences (`gm_flow_equiv`), and the edge maps and their inverses are near-free
(`gn_flow`), with the inverse `φ t₀ (t₀ + s)` identified through the group law of the reference flow.
Also: `sc eH N` is small for large `N`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- `sc eH N ≤ ε` for all large `N`. -/
lemma gz_sc_small (ε : ℝ) (hε : 0 < ε) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ N → sc eH N ≤ ε := by
  have hy : (0 : ℝ) < -eH := by unfold eH eta; norm_num
  obtain ⟨N₁, hN₁⟩ := gh_pow_large (-eH) (1 / ε) hy
  refine ⟨N₁, fun N hN hN1 => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hA : 1 / ε ≤ (N : ℝ) ^ (-eH) := hN₁ N hN
  have hmul : (N : ℝ) ^ (-eH) * (N : ℝ) ^ eH = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hB : 0 < (N : ℝ) ^ eH := Real.rpow_pos_of_pos hN0 _
  have h1 : 1 / ε * (N : ℝ) ^ eH ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hA hB.le
    linarith
  unfold sc
  calc (N : ℝ) ^ eH = ε * (1 / ε * (N : ℝ) ^ eH) := by field_simp
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
    _ = ε := mul_one ε

/-- The inverse of the flow equivalence `φ (t₀+s) t₀` is `φ t₀ (t₀+s)` (group law of the reference flow). -/
lemma gz_symm_coe (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ)
    (t₀ s : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad) (hs : t₀ + s ∈ paddedWindow T pad)
    (e : Phase ≃ᵐ Phase) (he : ⇑e = φ (t₀ + s) t₀) : ⇑e.symm = φ t₀ (t₀ + s) := by
  funext z
  have h : e (φ t₀ (t₀ + s) z) = z := by
    rw [he, hφ.comp (t₀ + s) hs t₀ ht₀ (t₀ + s) hs z]
    exact hφ.self (t₀ + s) hs z
  calc e.symm z = e.symm (e (φ t₀ (t₀ + s) z)) := by rw [h]
    _ = φ t₀ (t₀ + s) z := e.symm_apply_apply _

/-- The edge map `e` at time `s` and its inverse are near-free, with the constant of `gn_flow`. -/
lemma gz_edge_facts (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (Cfl H₀ : ℝ)
    (hflow : ∀ H : ℝ, 0 < H → H ≤ H₀ → ∀ t₀ ∈ Icc 0 T, ∀ u ∈ Icc 0 (3 * H), ∀ u' ∈ Icc 0 (3 * H),
        NearFree H (u' - u) Cfl (fun z => φ (t₀ + u') (t₀ + u) z))
    (H : ℝ) (hH : 0 < H) (hHH : H ≤ H₀) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 (3 * H))
    (hw0 : t₀ ∈ paddedWindow T pad) (hws : t₀ + s ∈ paddedWindow T pad)
    (e : Phase ≃ᵐ Phase) (he : ⇑e = φ (t₀ + s) t₀) :
    NearFree H s Cfl ⇑e ∧ NearFree H (-s) Cfl ⇑e.symm := by
  have h0 : (0 : ℝ) ∈ Icc 0 (3 * H) := ⟨le_rfl, by linarith [hs.1]⟩
  have h1 := hflow H hH hHH t₀ ht₀ 0 h0 s hs
  have h2 := hflow H hH hHH t₀ ht₀ s hs 0 h0
  simp only [add_zero, sub_zero, zero_sub] at h1 h2
  constructor
  · rw [he]
    exact h1
  · rw [gz_symm_coe T pad f φ hφ t₀ s hw0 hws e he]
    exact h2

/-- The flow equivalences of a family of mesh times: `E k` is the reference flow `φ (t₀ + s k) t₀`. -/
lemma gz_flows_exist (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (ι : Type) (s : ι → ℝ) (H : ℝ) (hs : ∀ k, s k ∈ Icc 0 (3 * H)) (hH : 3 * H ≤ pad / 2) :
    ∃ E : ι → (Phase ≃ᵐ Phase), (∀ k, ⇑(E k) = φ (t₀ + s k) t₀) ∧ ∀ k, MeasurePreserving (E k) volume volume := by
  have hpad : 0 < pad := hf.pad_pos
  have h : ∀ k, ∃ e : Phase ≃ᵐ Phase, (⇑e = φ (t₀ + s k) t₀) ∧ MeasurePreserving e volume volume := by
    intro k
    apply gm_flow_equiv T pad Cf cf f hf φ hφ t₀ ht₀ (s k)
    exact ⟨by linarith [ht₀.1, (hs k).1], by linarith [ht₀.2, (hs k).2]⟩
  choose E hE hEm using h
  exact ⟨E, hE, hEm⟩

end ChaosF.Proofs

end
