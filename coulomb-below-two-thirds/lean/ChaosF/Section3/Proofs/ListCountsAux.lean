module

public import ChaosF.Section3.Proofs.ListTypes
public import ChaosF.Section3.Proofs.GroupOmit
public import ChaosF.Section3.Proofs.ListMean
public import ChaosF.Section3.Proofs.TreeEnum

/-! # Auxiliary lemmas for the list counts (Job 3, `lca_`)

A batch of tuples disjoint from the omitted set contradicts the omission property; two tests
with a separation above `1` do not visit at two times; and the thresholds of the tree configurations
are met for large `N`. -/

@[expose] public section

open MeasureTheory Set Finset Classical Filter Topology

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- A family of tuples with disjoint supports, of size at least `b`, all in the events of a type, and
avoiding the omitted set `O`, contradicts the omission property. -/
lemma lca_no_batch {α Ty : Type*} {N m₀ : ℕ} (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (b : ℕ)
    (Z : Fin N → α) (O : Finset (Fin N))
    (hO : ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O)
    (σ : Ty) (Q : Finset (GoTup N m₀))
    (hQ : ∀ x ∈ Q, Function.Injective x.2 ∧ (fun j => Z (x.2 j)) ∈ E σ x.1.val)
    (hdis : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (goSupp x) (goSupp y))
    (hsupp : ∀ x ∈ Q, ∀ j, x.2 j ∉ O) (hb : b ≤ Q.card) : False := by
  obtain ⟨B, hBQ, hBc⟩ := Finset.exists_subset_card_eq hb
  have hG : GoBatch E b Z σ B :=
    ⟨hBc, fun x hx => hQ x (hBQ hx), fun x hx y hy hxy => hdis x (hBQ hx) y (hBQ hy) hxy⟩
  obtain ⟨x, hx, j, hj⟩ := hO σ B hG
  exact hsupp x (hBQ hx) j hj

/-- Two tests with `Ok` at `N, m` do not give a double visit at separation `D' > 1`, once `3 sc eH N ≤ 1`. -/
lemma lca_hit_small {φ : ℝ → ℝ → Phase → Phase} {t₀ K : ℝ} {N m : ℕ} {τ τ' : VisitTest}
    (hτ : τ.Ok φ t₀ N m) (hτ' : τ'.Ok φ t₀ N m) {D' : ℝ} (hD : 1 < D') (h3 : 3 * sc eH N ≤ 1) {z z' : Phase} :
    ¬ τ.Hit₂ φ t₀ K D' τ' z z' := by
  rintro ⟨u, u', hd, hu, hu'⟩
  have hu1 := hu.1
  have hu'1 := hu'.1
  have hs := hτ.slab
  have hs' := hτ'.slab
  have hA : u ≤ 1 := by linarith [hu1.2, hs.2]
  have hA' : u' ≤ 1 := by linarith [hu'1.2, hs'.2]
  have hB : 0 ≤ u := le_trans hs.1 hu1.1
  have hB' : 0 ≤ u' := le_trans hs'.1 hu'1.1
  have habs : |u - u'| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  linarith

/-- The threshold numerics: for large `N`, the grid scale is below half the threshold of the trees. -/
lemma lca_thr (m' : ℕ) (c₁ : ℝ) (hc : 0 < c₁) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
    vc_eps N m' ≤ sc (2 * eH) N * (N : ℝ) ^ c₁ / 2 ∧
      sc (2 * eH) N * (N : ℝ) ^ (c₁ / 2) ≤ sc (2 * eH) N * (N : ℝ) ^ c₁ / 2 := by
  have hs : -1 ≤ 2 * eH := by unfold eH eta; norm_num
  set y : ℝ := 3 + 3 * (m' : ℝ) + 2 * eH + c₁ with hy_def
  have hy : 0 < y := by
    have : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
    linarith
  have hev1 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-y) < 1 / 2 :=
    ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ (c₁ / 2) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < c₁ / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hev1.and (hev2.and (eventually_ge_atTop 2)))
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  obtain ⟨h1, h2, -⟩ := hN₁ N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvc : vc_eps N m' = (N : ℝ) ^ (-(3 + 3 * (m' : ℝ))) := by
    unfold vc_eps
    rw [Real.rpow_neg hN0.le, show (3 + 3 * (m' : ℝ)) = ((3 + 3 * m' : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    push_cast
    ring
  have hsplit : (N : ℝ) ^ (-(3 + 3 * (m' : ℝ))) = (N : ℝ) ^ (-y) * (N : ℝ) ^ (2 * eH + c₁) := by
    rw [← Real.rpow_add hN0]
    congr 1
    rw [hy_def]; ring
  have hsc : sc (2 * eH) N * (N : ℝ) ^ c₁ = (N : ℝ) ^ (2 * eH + c₁) := by
    rw [sc, ← Real.rpow_add hN0]
  constructor
  · rw [hvc, hsplit, hsc]
    have hp : 0 ≤ (N : ℝ) ^ (2 * eH + c₁) := (Real.rpow_pos_of_pos hN0 _).le
    have : (N : ℝ) ^ (-y) ≤ 1 / 2 := h1.le
    nlinarith
  · have hq : (N : ℝ) ^ c₁ = (N : ℝ) ^ (c₁ / 2) * (N : ℝ) ^ (c₁ / 2) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have hP : 0 ≤ (N : ℝ) ^ (2 * eH) * (N : ℝ) ^ (c₁ / 2) :=
      mul_nonneg (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hN0.le _)
    show (N : ℝ) ^ (2 * eH) * (N : ℝ) ^ (c₁ / 2) ≤ (N : ℝ) ^ (2 * eH) * (N : ℝ) ^ c₁ / 2
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_left h2 hP]

lemma lca_supp {N m₀ : ℕ} (hm : 0 < m₀) (j : Fin N) :
    goSupp (⟨⟨0, hm⟩, fun _ => j⟩ : GoTup N m₀) = {j} := by
  ext k
  simp [goSupp, eq_comm]

/-- Live labels: a family of singleton batches avoiding `O` contradicts the omission property. -/
lemma lca_live {Ty : Type*} {N m₀ : ℕ} (hm : 0 < m₀) (E : Ty → (n : ℕ) → Set (Fin (n + 1) → Phase))
    (b : ℕ) (Z : Fin N → Phase) (O : Finset (Fin N))
    (hO : ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O)
    (σ : Ty) (P : Fin N → Prop) (hP : ∀ j, P j → (fun _ : Fin 1 => Z j) ∈ E σ 0) :
    (live O P).card < b := by
  by_contra hcon
  push_neg at hcon
  let f : Fin N → GoTup N m₀ := fun j => ⟨⟨0, hm⟩, fun _ => j⟩
  have hf : Function.Injective f := fun a c h => congrArg (fun x : GoTup N m₀ => x.2 0) h
  have hQc : ((live O P).image f).card = (live O P).card := Finset.card_image_of_injective _ hf
  refine lca_no_batch E b Z O hO σ ((live O P).image f) ?_ ?_ ?_ (by rw [hQc]; exact hcon)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have haP : P a := (Finset.mem_filter.1 ha).2.2
    exact ⟨fun p q _ => Subsingleton.elim (α := Fin 1) p q, hP a haP⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    have hac : a ≠ c := fun h => hxy (by rw [h])
    rw [show goSupp (f a) = {a} from lca_supp hm a, show goSupp (f c) = {c} from lca_supp hm c]
    exact Finset.disjoint_singleton.2 hac
  · intro x hx j
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 ha).2.1

/-- A family of disjoint tree supports avoiding `O` with batch membership contradicts the omission property. -/
lemma lca_gen {Ty : Type*} {N m₀ : ℕ} (hm : 0 < m₀) (hN : 0 < N)
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → Phase))
    (b : ℕ) (Z : Fin N → Phase) (O : Finset (Fin N))
    (hO : ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O)
    (σ : Ty) (𝒯 : Finset (Finset (Fin N))) (hdisj : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T')
    (hTO : ∀ T ∈ 𝒯, ∀ j ∈ T, j ∉ O)
    (hX : ∀ T ∈ 𝒯, ∃ x : GoTup N m₀, goSupp x = T ∧ Function.Injective x.2 ∧
      (fun j => Z (x.2 j)) ∈ E σ x.1.val) :
    𝒯.card < b := by
  by_contra hcon
  push_neg at hcon
  haveI : Nonempty (GoTup N m₀) := ⟨⟨⟨0, hm⟩, fun _ => ⟨0, hN⟩⟩⟩
  choose! X hX using hX
  have hinj : Set.InjOn X 𝒯 := by
    intro T hT T' hT' h
    by_contra hne
    have e1 := (hX T hT).1
    have e2 := (hX T' hT').1
    rw [h] at e1
    exact hne (e1.symm.trans e2)
  have hcard : (𝒯.image X).card = 𝒯.card := Finset.card_image_of_injOn hinj
  refine lca_no_batch E b Z O hO σ (𝒯.image X) ?_ ?_ ?_ (by rw [hcard]; exact hcon)
  · intro x hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(hX T hT).2.1, (hX T hT).2.2⟩
  · intro x hx y hy hxy
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hy
    have hne : T ≠ T' := fun h => hxy (by rw [h])
    rw [(hX T hT).1, (hX T' hT').1]
    exact hdisj T hT T' hT' hne
  · intro x hx j
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hx
    refine hTO T hT _ ?_
    have h1 : (X T).2 j ∈ goSupp (X T) := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [(hX T hT).1] at h1
    exact h1

/-- A tree of `n + 1` labels with a double visit gives a configuration in the level-`n` set. -/
lemma lcn_tree_mem {φ : ℝ → ℝ → Phase → Phase} {t₀ K c₁ D₀ : ℝ} {N : ℕ} (Z : Config N)
    (Λ₁ Λ₂ : Finset VisitTest) (n : ℕ) (Tr : Finset (Fin N)) (hT : Tr.card = n + 1)
    (hc : ((linkGraph φ t₀ Z).induce (Tr : Set (Fin N))).Connected)
    (hD : ¬ D₀ < sc (2 * eH) N * (N : ℝ) ^ c₁)
    (hit : ∃ j ∈ Tr, ∃ j' ∈ Tr, ∃ τ ∈ Λ₁, ∃ τ' ∈ Λ₂, τ.Hit₂ φ t₀ (K + 1) D₀ τ' (Z j) (Z j')) :
    ∃ t : Fin (n + 1) → Fin N, Function.Injective t ∧ Set.range t = (Tr : Set (Fin N)) ∧
      (fun k => Z (t k)) ∈ lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n := by
  obtain ⟨t, hti, hrange, parent, hpar, hadj⟩ := te_enum (linkGraph φ t₀ Z) Tr n hT hc
  refine ⟨t, hti, hrange, ?_⟩
  obtain ⟨j, hj, j', hj', τ, hτ, τ', hτ', hH⟩ := hit
  have hjr : j ∈ Set.range t := by rw [hrange]; exact Finset.mem_coe.2 hj
  have hj'r : j' ∈ Set.range t := by rw [hrange]; exact Finset.mem_coe.2 hj'
  obtain ⟨i, rfl⟩ := hjr
  obtain ⟨i', rfl⟩ := hj'r
  cases n with
  | zero =>
    have e1 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    have e2 : i' = 0 := Fin.ext (Nat.lt_one_iff.1 i'.isLt)
    subst e1
    subst e2
    simp only [lcE, Set.mem_setOf_eq]
    exact ⟨τ, hτ, τ', hτ', hH⟩
  | succ k =>
    simp only [lcE, hD, if_false, Set.mem_setOf_eq]
    exact ⟨parent, hpar, i, i', τ, hτ, τ', hτ', fun u => te_linked_of_adj Z (hadj u), hH⟩

end ChaosF.Proofs
