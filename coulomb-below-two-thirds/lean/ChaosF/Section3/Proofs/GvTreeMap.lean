module

public import ChaosF.Section3.Proofs.GvNearFree
public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 3: the tree map of a group (step (B) of `group_visit_mean`)

Fix a rooted tree on the vertices `0, …, n` with parent `parent u ≤ u` of the edge `u` (the edge `u` joins vertex `u+1` to
`parent u`), and for each edge a measure-preserving map `Fl u` (the flow from time `0` to the mesh time of the edge).
The vertices are built from the root value `z` and the edge increments `w u`:
`y 0 = z`, `y (u+1) = (Fl u)⁻¹ (Fl u (y (parent u)) + w u)`.

The recursion is run on arrays indexed by `ℕ` (`gmSeq`): the array after `m` stages is correct at the indices `≤ m`,
so that no dependent-type bookkeeping is needed.  The `Fin`-facing map is `gmTree`.

Results: the two equations `gm_tree_zero`, `gm_tree_succ`; measure preservation `gm_measurePreserving`; the inverse
`gm_tree_inv` and the bijection `gmEquiv` (so the preimage of a set has the same measure); the near-free property
`gm_nearfree`; and the flow equivalence `gm_flow_equiv`, which provides the maps `Fl u` for the reference flow. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-! ## The vertex array (`ℕ`-indexed recursion) -/

/-- The vertex array after `m` stages: the stage-`(k+1)` array sets the vertex `k+1` from the stage-`k` array. -/
def gmSeq (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) : ℕ → ℕ → Phase
  | 0 => fun _ => z
  | k + 1 => fun j =>
      if j = k + 1 then (Fl k).symm (Fl k (gmSeq Fl par w z k (par k)) + w k) else gmSeq Fl par w z k j

lemma gm_seq_succ_ne (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) (k j : ℕ)
    (hj : j ≠ k + 1) : gmSeq Fl par w z (k + 1) j = gmSeq Fl par w z k j := by
  simp [gmSeq, hj]

lemma gm_seq_succ_self (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) (k : ℕ) :
    gmSeq Fl par w z (k + 1) (k + 1) = (Fl k).symm (Fl k (gmSeq Fl par w z k (par k)) + w k) := by
  simp [gmSeq]

lemma gm_seq_zero_vertex (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) (m : ℕ) :
    gmSeq Fl par w z m 0 = z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gm_seq_succ_ne Fl par w z m 0 (by omega), ih]

/-- Stability: a vertex `j ≤ k` is not changed by the later stages. -/
lemma gm_seq_stab (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) (k j : ℕ)
    (hj : j ≤ k) (m : ℕ) (hm : k ≤ m) : gmSeq Fl par w z m j = gmSeq Fl par w z k j := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih => rw [gm_seq_succ_ne Fl par w z m j (by omega), ih]

/-- The stage-`m` array depends only on the increments of the edges `< m`. -/
lemma gm_seq_congr (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w w' : ℕ → Phase) (z : Phase) (m : ℕ) :
    ∀ j : ℕ, (∀ k < m, w k = w' k) → gmSeq Fl par w z m j = gmSeq Fl par w' z m j := by
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    intro j hw
    by_cases hj : j = m + 1
    · subst hj
      rw [gm_seq_succ_self, gm_seq_succ_self, ih (par m) (fun k hk => hw k (by omega)), hw m (by omega)]
    · rw [gm_seq_succ_ne Fl par w z m j hj, gm_seq_succ_ne Fl par w' z m j hj]
      exact ih j (fun k hk => hw k (by omega))

/-- The recursion for the newest vertex, with the older vertices stable. -/
lemma gm_seq_rec (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) (u n : ℕ)
    (hu : u < n) (hpar : par u ≤ u) :
    gmSeq Fl par w z n (u + 1) = (Fl u).symm (Fl u (gmSeq Fl par w z n (par u)) + w u) := by
  rw [gm_seq_stab Fl par w z (u + 1) (u + 1) le_rfl n (by omega), gm_seq_succ_self,
    gm_seq_stab Fl par w z u (par u) hpar n (by omega)]

/-- If the array satisfies the recursion, it is the given sequence `Y` up to the stage `n`. -/
lemma gm_seq_eq_of_rec (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (w : ℕ → Phase) (z : Phase) (n : ℕ)
    (Y : ℕ → Phase) (hY0 : Y 0 = z) (hpar : ∀ k, par k ≤ k)
    (hrec : ∀ k < n, Y (k + 1) = (Fl k).symm (Fl k (Y (par k)) + w k)) :
    ∀ m, m ≤ n → ∀ j, j ≤ m → gmSeq Fl par w z m j = Y j := by
  intro m
  induction m with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hY0]
    rfl
  | succ m ih =>
    intro hm j hj
    by_cases hjm : j = m + 1
    · subst hjm
      rw [gm_seq_succ_self, ih (by omega) (par m) (hpar m), hrec m (by omega)]
    · rw [gm_seq_succ_ne Fl par w z m j hjm]
      exact ih (by omega) j (by omega)

/-! ## The `Fin`-facing tree map -/

/-- The edge maps, extended by the identity beyond the edges. -/
def gmFl (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) : ℕ → (Phase ≃ᵐ Phase) :=
  fun k => if h : k < n then Fl ⟨k, h⟩ else MeasurableEquiv.refl Phase

/-- The parent of the edge, as a natural number, extended by `0`. -/
def gmPar (n : ℕ) (parent : Fin n → Fin (n + 1)) : ℕ → ℕ :=
  fun k => if h : k < n then (parent ⟨k, h⟩ : ℕ) else 0

/-- The increments, extended by `0`. -/
def gmW (n : ℕ) (w : Fin n → Phase) : ℕ → Phase :=
  fun k => if h : k < n then w ⟨k, h⟩ else 0

/-- **The tree map** `(z, w) ↦ (y 0, …, y n)`, with `y 0 = z`, `y (u+1) = (Fl u)⁻¹ (Fl u (y (parent u)) + w u)`. -/
def gmTree (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (p : Phase × (Fin n → Phase)) : Fin (n + 1) → Phase :=
  fun i => gmSeq (gmFl n Fl) (gmPar n parent) (gmW n p.2) p.1 n i.val

lemma gm_fl_val (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (u : Fin n) : gmFl n Fl u.val = Fl u := by
  simp [gmFl]

lemma gm_par_val (n : ℕ) (parent : Fin n → Fin (n + 1)) (u : Fin n) :
    gmPar n parent u.val = (parent u).val := by
  simp [gmPar]

lemma gm_w_val (n : ℕ) (w : Fin n → Phase) (u : Fin n) : gmW n w u.val = w u := by
  simp [gmW]

lemma gm_par_le (n : ℕ) (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1)
    (k : ℕ) : gmPar n parent k ≤ k := by
  unfold gmPar
  split_ifs with h
  · exact Nat.lt_succ_iff.1 (hpar ⟨k, h⟩)
  · exact Nat.zero_le _

lemma gm_fl_mp (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (hFl : ∀ u, MeasurePreserving (Fl u) volume volume)
    (k : ℕ) : MeasurePreserving (gmFl n Fl k) volume volume := by
  unfold gmFl
  split_ifs with h
  · exact hFl _
  · exact MeasurePreserving.id volume

/-- **The first equation.** -/
lemma gm_tree_zero (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (p : Phase × (Fin n → Phase)) : gmTree n Fl parent p 0 = p.1 := by
  simp only [gmTree]
  rw [Fin.val_zero]
  exact gm_seq_zero_vertex _ _ _ _ _

/-- **The second equation**: `y (u+1) = (Fl u)⁻¹ (Fl u (y (parent u)) + w u)`. -/
lemma gm_tree_succ (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (hpar : ∀ u : Fin n, (parent u).val < u.val + 1) (p : Phase × (Fin n → Phase)) (u : Fin n) :
    gmTree n Fl parent p u.succ = (Fl u).symm (Fl u (gmTree n Fl parent p (parent u)) + p.2 u) := by
  simp only [gmTree]
  rw [Fin.val_succ, gm_seq_rec (gmFl n Fl) (gmPar n parent) (gmW n p.2) p.1 u.val n u.isLt
    (gm_par_le n parent hpar u.val), gm_fl_val, gm_w_val, gm_par_val]

/-! ## Measure preservation -/

/-- The pi measure on `Fin n → Phase` is s-finite (the instance search does not see it through `volume`). -/
instance gm_sfinite_pi (n : ℕ) : SFinite (volume : Measure (Fin n → Phase)) := by
  show SFinite (Measure.pi fun _ : Fin n => (volume : Measure Phase))
  haveI : SigmaFinite (Measure.pi fun _ : Fin n => (volume : Measure Phase)) :=
    MeasureTheory.Measure.pi.sigmaFinite _
  infer_instance

/-- Translation of the phase space preserves the volume (product of the translations on `Pos`). -/
lemma gm_trans_mp (c : Phase) : MeasurePreserving (fun a : Phase => c + a) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure Pos) c.1).prod
    (measurePreserving_add_left (volume : Measure Pos) c.2)
  rw [← Measure.volume_eq_prod] at h
  exact h

/-- The measurable splitting of `Fin (n+1) → Phase` at the last coordinate. -/
lemma gm_split_mp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) (Fin.last n))
      volume (volume.prod volume) :=
  measurePreserving_piFinSuccAbove (fun _ => volume) (Fin.last n)

/-- The last coordinate and the others of the split `Fin (n+2) → Phase ≃ Phase × (Fin (n+1) → Phase)`. -/
lemma gm_split_last (n : ℕ) (b : Phase) (y : Fin (n + 1) → Phase) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Phase) (Fin.last (n + 1))).symm (b, y)
      (Fin.last (n + 1)) = b := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

lemma gm_split_cast (n : ℕ) (b : Phase) (y : Fin (n + 1) → Phase) (j : Fin (n + 1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Phase) (Fin.last (n + 1))).symm (b, y)
      (Fin.castSucc j) = y j := by
  rw [← Fin.succAbove_last_apply]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- **The inductive step, explicitly**: the array with `n+1` edges is the array with `n` edges, extended by the newest vertex. -/
lemma gm_succ_formula (Fl : ℕ → (Phase ≃ᵐ Phase)) (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k) (n : ℕ)
    (z : Phase) (w : Fin (n + 1) → Phase) :
    (fun i : Fin (n + 2) => gmSeq Fl par (gmW (n + 1) w) z (n + 1) i.val) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Phase) (Fin.last (n + 1))).symm
        ((Fl n).symm (Fl n ((fun i : Fin (n + 1) => gmSeq Fl par (gmW n (fun j => w ((Fin.last n).succAbove j))) z n i.val)
          ⟨par n, Nat.lt_succ_of_le (hpar n)⟩) + w (Fin.last n)),
          fun i : Fin (n + 1) => gmSeq Fl par (gmW n (fun j => w ((Fin.last n).succAbove j))) z n i.val) := by
  have hw : ∀ k < n, gmW (n + 1) w k = gmW n (fun j => w ((Fin.last n).succAbove j)) k := by
    intro k hk
    have hk' : k < n + 1 := by omega
    simp [gmW, hk, hk', Fin.succAbove_last]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [gm_split_last]
    simp only [Fin.val_last]
    rw [gm_seq_succ_self]
    have h1 := gm_seq_congr Fl par (gmW (n + 1) w) (gmW n (fun j => w ((Fin.last n).succAbove j))) z n
      (par n) hw
    have h2 : gmW (n + 1) w n = w (Fin.last n) := by
      unfold gmW
      rw [dif_pos (Nat.lt_succ_self n)]
      rfl
    rw [h1, h2]
  · rw [gm_split_cast]
    simp only [Fin.val_castSucc]
    rw [gm_seq_succ_ne Fl par (gmW (n + 1) w) z n j.val (by omega)]
    exact gm_seq_congr Fl par (gmW (n + 1) w) (gmW n (fun j => w ((Fin.last n).succAbove j))) z n j.val hw

/-- The unscaled statement, for the `ℕ`-indexed data: the tree map is measure preserving, by induction on the number of edges. -/
lemma gm_mp_nat (Fl : ℕ → (Phase ≃ᵐ Phase)) (hFl : ∀ k, MeasurePreserving (Fl k) volume volume)
    (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k) (n : ℕ) :
    MeasurePreserving (fun p : Phase × (Fin n → Phase) => fun i : Fin (n + 1) => gmSeq Fl par (gmW n p.2) p.1 n i.val)
      (volume.prod volume) volume := by
  induction n with
  | zero =>
    have h := MeasurePreserving.symm _ (gm_split_mp 0)
    convert h using 1
    funext p i
    have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hi]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, gmSeq]
  | succ n ih =>
    have hp : par n < n + 1 := Nat.lt_succ_of_le (hpar n)
    have A1 := (MeasurePreserving.id (volume : Measure Phase)).prod (gm_split_mp n)
    have A2 := (MeasurePreserving.id (volume : Measure Phase)).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure Phase)) (ν := (volume : Measure (Fin n → Phase))))
    have A3 := MeasurePreserving.symm _ (measurePreserving_prodAssoc (volume : Measure Phase)
      (volume : Measure (Fin n → Phase)) (volume : Measure Phase))
    have A4 := ih.prod (MeasurePreserving.id (volume : Measure Phase))
    have hmeasF : Measurable (fun q : (Fin (n + 1) → Phase) × Phase =>
        (Fl n).symm (Fl n (q.1 ⟨par n, hp⟩) + q.2)) :=
      (Fl n).symm.measurable.comp (((Fl n).measurable.comp ((measurable_pi_apply _).comp measurable_fst)).add
        measurable_snd)
    have hae : ∀ y : Fin (n + 1) → Phase, Measure.map (fun a : Phase => (Fl n).symm (Fl n (y ⟨par n, hp⟩) + a))
        volume = volume := by
      intro y
      have h1 : MeasurePreserving (fun a : Phase => Fl n (y ⟨par n, hp⟩) + a) volume volume :=
        gm_trans_mp _
      exact ((MeasurePreserving.symm _ (hFl n)).comp h1).map_eq
    have A5 := MeasurePreserving.skew_product (μa := (volume : Measure (Fin (n + 1) → Phase)))
      (μc := (volume : Measure Phase)) (μd := (volume : Measure Phase)) (g := fun (y : Fin (n + 1) → Phase)
        (a : Phase) => (Fl n).symm (Fl n (y ⟨par n, hp⟩) + a)) (MeasurePreserving.id _)
      hmeasF (Filter.Eventually.of_forall hae)
    have A6 := Measure.measurePreserving_swap (μ := (volume : Measure (Fin (n + 1) → Phase)))
      (ν := (volume : Measure Phase))
    have A7 := MeasurePreserving.symm _ (gm_split_mp (n + 1))
    have C := ((((((A7.comp A6).comp A5).comp A4).comp A3).comp A2).comp A1)
    have key : (fun p : Phase × (Fin (n + 1) → Phase) => fun i : Fin (n + 2) =>
        gmSeq Fl par (gmW (n + 1) p.2) p.1 (n + 1) i.val) =
        fun p : Phase × (Fin (n + 1) → Phase) =>
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Phase) (Fin.last (n + 1))).symm
            ((Fl n).symm (Fl n ((fun i : Fin (n + 1) => gmSeq Fl par (gmW n (fun j => p.2 ((Fin.last n).succAbove j)))
              p.1 n i.val) ⟨par n, Nat.lt_succ_of_le (hpar n)⟩) + p.2 (Fin.last n)),
              fun i : Fin (n + 1) => gmSeq Fl par (gmW n (fun j => p.2 ((Fin.last n).succAbove j))) p.1 n i.val) := by
      funext p
      exact gm_succ_formula Fl par hpar n p.1 p.2
    rw [key]
    exact C

/-- **Measure preservation of the tree map.** -/
theorem gm_measurePreserving (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (hFl : ∀ u, MeasurePreserving (Fl u) volume volume)
    (parent : Fin n → Fin (n + 1)) (hpar : ∀ u, (parent u).val < u.val + 1) :
    MeasurePreserving (gmTree n Fl parent) (volume.prod volume) volume :=
  gm_mp_nat (gmFl n Fl) (gm_fl_mp n Fl hFl) (gmPar n parent) (gm_par_le n parent hpar) n

/-! ## The inverse: the increments are read off from the vertices -/

/-- The inverse map `y ↦ (y 0, (Fl u (y (u+1)) - Fl u (y (parent u)))_u)`. -/
def gmInv (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1)) (y : Fin (n + 1) → Phase) :
    Phase × (Fin n → Phase) :=
  (y 0, fun u => Fl u (y u.succ) - Fl u (y (parent u)))

lemma gm_inv_measurable (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1)) :
    Measurable (gmInv n Fl parent) := by
  unfold gmInv
  refine Measurable.prodMk (measurable_pi_apply 0) (measurable_pi_iff.mpr fun u => ?_)
  exact ((Fl u).measurable.comp (measurable_pi_apply _)).sub ((Fl u).measurable.comp (measurable_pi_apply _))

/-- Left inverse: the increments are recovered from the tree. -/
lemma gm_inv_tree (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (hpar : ∀ u : Fin n, (parent u).val < u.val + 1) (p : Phase × (Fin n → Phase)) :
    gmInv n Fl parent (gmTree n Fl parent p) = p := by
  refine Prod.ext (gm_tree_zero n Fl parent p) (funext fun u => ?_)
  show Fl u (gmTree n Fl parent p u.succ) - Fl u (gmTree n Fl parent p (parent u)) = p.2 u
  rw [gm_tree_succ n Fl parent hpar p u, MeasurableEquiv.apply_symm_apply, add_sub_cancel_left]

/-- Right inverse: every vertex array is the tree of its own root and increments. -/
lemma gm_tree_inv (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (parent : Fin n → Fin (n + 1))
    (hpar : ∀ u : Fin n, (parent u).val < u.val + 1) (y : Fin (n + 1) → Phase) :
    gmTree n Fl parent (gmInv n Fl parent y) = y := by
  funext i
  have hY0 : (fun j : ℕ => if h : j < n + 1 then y ⟨j, h⟩ else 0) 0 = (gmInv n Fl parent y).1 := by
    simp [gmInv]
  have hrec : ∀ k < n, (fun j : ℕ => if h : j < n + 1 then y ⟨j, h⟩ else 0) (k + 1) =
      (gmFl n Fl k).symm (gmFl n Fl k ((fun j : ℕ => if h : j < n + 1 then y ⟨j, h⟩ else 0) (gmPar n parent k))
        + gmW n (gmInv n Fl parent y).2 k) := by
    intro k hk
    have e1 : gmFl n Fl k = Fl ⟨k, hk⟩ := by simp [gmFl, hk]
    have e2 : gmPar n parent k = (parent ⟨k, hk⟩).val := by simp [gmPar, hk]
    have e3 : gmW n (gmInv n Fl parent y).2 k =
        Fl ⟨k, hk⟩ (y (⟨k, hk⟩ : Fin n).succ) - Fl ⟨k, hk⟩ (y (parent ⟨k, hk⟩)) := by
      simp [gmW, gmInv, hk]
    rw [e1, e2, e3]
    dsimp only
    rw [dif_pos (by omega : k + 1 < n + 1), dif_pos (parent ⟨k, hk⟩).isLt]
    simp
  have hm := gm_seq_eq_of_rec (gmFl n Fl) (gmPar n parent) (gmW n (gmInv n Fl parent y).2)
    (gmInv n Fl parent y).1 n (fun j : ℕ => if h : j < n + 1 then y ⟨j, h⟩ else 0) hY0
    (gm_par_le n parent hpar) hrec n le_rfl i.val (by omega)
  simp only [gmTree]
  rw [hm]
  simp [i.isLt]

/-- The tree map is a measurable bijection, with the measurable inverse `gmInv`. -/
def gmEquiv (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (hFl : ∀ u, MeasurePreserving (Fl u) volume volume)
    (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1) :
    (Phase × (Fin n → Phase)) ≃ᵐ (Fin (n + 1) → Phase) where
  toFun := gmTree n Fl parent
  invFun := gmInv n Fl parent
  left_inv := gm_inv_tree n Fl parent hpar
  right_inv := gm_tree_inv n Fl parent hpar
  measurable_toFun := (gm_measurePreserving n Fl hFl parent hpar).measurable
  measurable_invFun := gm_inv_measurable n Fl parent

/-- **Volume of preimages.** For every set `E` of phase-space configurations `y`, the set of `(z, w)` whose tree lies in `E`
has the same volume as `E`. -/
theorem gm_preimage (n : ℕ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (hFl : ∀ u, MeasurePreserving (Fl u) volume volume)
    (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1)
    (E : Set (Fin (n + 1) → Phase)) :
    volume (gmTree n Fl parent ⁻¹' E) = volume E :=
  MeasurePreserving.measure_preimage_equiv (f := gmEquiv n Fl hFl parent hpar)
    (gm_measurePreserving n Fl hFl parent hpar) E

/-! ## Near-free maps: the vertices of the tree are near-free in the root -/

lemma gm_nearfree_mono (H t c C : ℝ) (G : Phase → Phase) (hH : 0 ≤ H) (hc : c ≤ C) (h : NearFree H t c G) :
    NearFree H t C G := by
  intro z z'
  obtain ⟨h1, h2⟩ := h z z'
  have hn := norm_nonneg (z - z')
  exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg H)) hn),
    le_trans h2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hH) hn)⟩

/-- The constants of one vertex step: composition with `Fl u`, then the translation, then `(Fl u)⁻¹`. -/
def gmC1 (C₀ c : ℝ) : ℝ := 5 * (c + C₀ * (5 + c))
def gmC2 (C₀ c : ℝ) : ℝ := 5 * (gmC1 C₀ c + 0 * (5 + gmC1 C₀ c))
def gmC3 (C₀ c : ℝ) : ℝ := 5 * (gmC2 C₀ c + C₀ * (5 + gmC2 C₀ c))

lemma gmC_nonneg (C₀ c : ℝ) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c) : 0 ≤ gmC3 C₀ c := by
  have h1 : 0 ≤ gmC1 C₀ c := by
    unfold gmC1
    exact mul_nonneg (by norm_num) (add_nonneg hc (mul_nonneg hC₀ (by linarith)))
  have h2 : 0 ≤ gmC2 C₀ c := by
    unfold gmC2
    exact mul_nonneg (by norm_num) (add_nonneg h1 (mul_nonneg (le_refl 0) (by linarith)))
  unfold gmC3
  exact mul_nonneg (by norm_num) (add_nonneg h2 (mul_nonneg hC₀ (by linarith)))

/-- One vertex step: a near-free map followed by a translation and an inverse near-free map is near-free with time `0`. -/
lemma gm_step_nearfree (H C₀ s : ℝ) (F Finv : Phase → Phase) (v : Phase) (A : Phase → Phase) (c : ℝ)
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hs0 : 0 ≤ s) (hs : s ≤ 3 * H)
    (hA : NearFree H 0 c A) (hF : NearFree H s C₀ F) (hFi : NearFree H (-s) C₀ Finv) :
    NearFree H 0 (gmC3 C₀ c) (fun z => Finv (F (A z) + v)) := by
  have ht0 : |(0 : ℝ)| ≤ 3 * H := by rw [abs_zero]; linarith
  have hs' : |s| ≤ 3 * H := by rw [abs_of_nonneg hs0]; exact hs
  have hc1 : 0 ≤ gmC1 C₀ c := by
    unfold gmC1
    exact mul_nonneg (by norm_num) (add_nonneg hc (mul_nonneg hC₀ (by linarith)))
  have hc2 : 0 ≤ gmC2 C₀ c := by
    unfold gmC2
    exact mul_nonneg (by norm_num) (add_nonneg hc1 (mul_nonneg (le_refl 0) (by linarith)))
  have hB := gn_comp H 0 s c C₀ hH0 hH1 hc hC₀ ht0 hs' A F hA hF
  have hs2 : |0 + s| ≤ 3 * H := by rw [zero_add, abs_of_nonneg hs0]; exact hs
  have hT := gn_comp H (0 + s) 0 (gmC1 C₀ c) 0 hH0 hH1 hc1 le_rfl hs2 ht0 (F ∘ A) (fun x => x + v) hB
    (gn_translate H v)
  have hs3 : |(0 + s) + 0| ≤ 3 * H := by rw [add_zero, zero_add, abs_of_nonneg hs0]; exact hs
  have hs4 : |-s| ≤ 3 * H := by rw [abs_neg, abs_of_nonneg hs0]; exact hs
  have hD := gn_comp H ((0 + s) + 0) (-s) (gmC2 C₀ c) C₀ hH0 hH1 hc2 hC₀ hs3 hs4
    ((fun x => x + v) ∘ (F ∘ A)) Finv hT hFi
  have ht : (0 + s + 0) + -s = 0 := by ring
  rw [ht] at hD
  exact hD

/-- **Near-freeness of the tree.** If the edge maps and their inverses are near-free with the times `s u ∈ [0, 3H]`,
then every vertex, as a function of the root, is near-free with time `0` and a constant depending only on `n`, `C₀`
and the tree (not on the increments `w`). -/
theorem gm_nearfree (n : ℕ) (H C₀ : ℝ) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hC₀ : 0 ≤ C₀)
    (Fl : Fin n → (Phase ≃ᵐ Phase)) (s : Fin n → ℝ) (hs : ∀ u, 0 ≤ s u ∧ s u ≤ 3 * H)
    (hF : ∀ u, NearFree H (s u) C₀ (Fl u)) (hFi : ∀ u, NearFree H (-(s u)) C₀ (Fl u).symm)
    (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Fin n → Phase, ∀ i : Fin (n + 1),
      NearFree H 0 C (fun z => gmTree n Fl parent (z, w) i) := by
  have key : ∀ m : ℕ, ∀ i : Fin (n + 1), i.val = m →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ w : Fin n → Phase, NearFree H 0 c (fun z => gmTree n Fl parent (z, w) i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos i.val with h0 | hpos
      · refine ⟨0, le_rfl, fun w => ?_⟩
        have hi0 : i = 0 := Fin.ext (by simp [h0])
        subst hi0
        have hfun : (fun z => gmTree n Fl parent (z, w) 0) = fun z => z :=
          funext fun z => gm_tree_zero n Fl parent (z, w)
        rw [hfun]
        intro z z'
        simp
      · obtain ⟨u, hu⟩ : ∃ u, i.val = u + 1 := ⟨i.val - 1, by omega⟩
        have hun : u < n := by have := i.isLt; omega
        have hi' : i = (⟨u, hun⟩ : Fin n).succ := Fin.ext (by simp [hu])
        have hpu : (parent ⟨u, hun⟩).val < m := by
          have h1 : (parent ⟨u, hun⟩).val < u + 1 := hpar ⟨u, hun⟩
          omega
        obtain ⟨cp, hcp0, hcp⟩ := ih (parent ⟨u, hun⟩).val hpu (parent ⟨u, hun⟩) rfl
        refine ⟨gmC3 C₀ cp, gmC_nonneg C₀ cp hC₀ hcp0, fun w => ?_⟩
        subst hi'
        have hfun : (fun z => gmTree n Fl parent (z, w) (⟨u, hun⟩ : Fin n).succ) =
            fun z => (Fl ⟨u, hun⟩).symm ((Fl ⟨u, hun⟩) (gmTree n Fl parent (z, w) (parent ⟨u, hun⟩)) + w ⟨u, hun⟩) :=
          funext fun z => gm_tree_succ n Fl parent hpar (z, w) ⟨u, hun⟩
        rw [hfun]
        exact gm_step_nearfree H C₀ (s ⟨u, hun⟩) (Fl ⟨u, hun⟩) (Fl ⟨u, hun⟩).symm (w ⟨u, hun⟩)
          (fun z => gmTree n Fl parent (z, w) (parent ⟨u, hun⟩)) cp hH0 hH1 hcp0 hC₀ (hs _).1 (hs _).2
          (hcp w) (hF _) (hFi _)
  choose c hc0 hc using fun i : Fin (n + 1) => key i.val i rfl
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc0 i), fun w i => ?_⟩
  exact gm_nearfree_mono H 0 (c i) (∑ i, c i) _ hH0 (Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_univ i))
    (hc i w)

/-! ## The flow equivalence: the reference flow pushes the one-mark law -/

/-- For a reference flow, `z ↦ φ (t₀+s) t₀ z` is a measure-preserving bijection with inverse `φ t₀ (t₀+s)`. -/
theorem gm_flow_equiv (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (s : ℝ)
    (hs : t₀ + s ∈ Icc (-pad / 2) (T + pad / 2)) :
    ∃ e : Phase ≃ᵐ Phase, (⇑e = φ (t₀ + s) t₀) ∧ MeasurePreserving e volume volume := by
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have ht0 : t₀ ∈ Ioo (-pad / 2) (T + pad / 2) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hw0 : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
  have hwS : t₀ + s ∈ paddedWindow T pad := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hmp, _⟩ := sp_flow_push T pad Cf cf f hf φ hφ hpad hT (t₀ + s) hs t₀ ht0
  have hc1 : Continuous (φ (t₀ + s) t₀) := sp_cont T pad f φ hφ (t₀ + s) t₀ hwS hw0
  have hc2 : Continuous (φ t₀ (t₀ + s)) := sp_cont T pad f φ hφ t₀ (t₀ + s) hw0 hwS
  have hl : ∀ z : Phase, φ t₀ (t₀ + s) (φ (t₀ + s) t₀ z) = z := fun z => by
    rw [hφ.comp t₀ hw0 (t₀ + s) hwS t₀ hw0 z]
    exact hφ.self t₀ hw0 z
  have hr : ∀ z : Phase, φ (t₀ + s) t₀ (φ t₀ (t₀ + s) z) = z := fun z => by
    rw [hφ.comp (t₀ + s) hwS t₀ hw0 (t₀ + s) hwS z]
    exact hφ.self (t₀ + s) hwS z
  exact ⟨⟨⟨φ (t₀ + s) t₀, φ t₀ (t₀ + s), hl, hr⟩, hc1.measurable, hc2.measurable⟩, rfl, hmp⟩

end ChaosF.Proofs

end
