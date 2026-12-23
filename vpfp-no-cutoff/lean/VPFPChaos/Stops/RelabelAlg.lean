module

public import VPFPChaos.Stops.Reductions

/-! # Relabelling invariance of the stop data (Q5, part 1)

A relabelling of a configuration by a permutation `π`, followed by a common translation `a` of
the positions, leaves `Disc`, `Good`, `ζ_1`, `W_N` and `A_t` invariant. This is the algebraic part
of the proof of `dual_relabel`; the process part is in `Relabel.lean`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

/-- Relabel a configuration by `π` and shift all positions by a common `a`. -/
def permShift {N : ℕ} (π : Equiv.Perm (Fin N)) (a : Pos) (c : Config N) : Config N :=
  fun j => ((c (π j)).1 + a, (c (π j)).2)

/-- Relabel the noise paths by `π`. -/
def permNoise {N : ℕ} (π : Equiv.Perm (Fin N)) (w : Fin N → C(ℝ≥0, Pos)) :
    Fin N → C(ℝ≥0, Pos) :=
  fun j => w (π j)

/-- Reindexing a universally quantified statement over pairs by a permutation. -/
theorem perm_forall2 {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Fin N → Prop) :
    (∀ i j, P (π i) (π j)) ↔ ∀ k l, P k l :=
  ⟨fun h k l => by simpa using h (π.symm k) (π.symm l), fun h i j => h _ _⟩

/-- Reindexing a universally quantified statement over labels by a permutation. -/
theorem perm_forall1 {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Prop) :
    (∀ i, P (π i)) ↔ ∀ k, P k :=
  ⟨fun h k => by simpa using h (π.symm k), fun h i => h _⟩

/-- A common translation does not change the distance of two particles. -/
theorem rd_add_common {G : Geometry} (x y a : Pos) : rd G (x + a) (y + a) = rd G x y := by
  unfold rd; rw [add_sub_add_right_eq_sub]

/-- The force on particle `i` of a relabelled, shifted configuration is the force on `π i`. -/
theorem forceKt_permShift {N : ℕ} (Kt : Pos → Pos) (π : Equiv.Perm (Fin N)) (a : Pos)
    (c : Config N) (i : Fin N) :
    forceKt Kt N (permShift π a c) i = forceKt Kt N c (π i) := by
  unfold forceKt permShift
  simp only [add_sub_add_right_eq_sub]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ (π i))]
  have hs : ∑ j, Kt ((c (π i)).1 - (c (π j)).1) = ∑ k, Kt ((c (π i)).1 - (c k).1) :=
    Equiv.sum_comp π (fun k => Kt ((c (π i)).1 - (c k).1))
  rw [hs]

/-- The row sum `Q_i` of a relabelled, shifted configuration is the row sum of `π i`. -/
theorem Qi_permShift {G : Geometry} {N : ℕ} (π : Equiv.Perm (Fin N)) (a : Pos) (c : Config N)
    (i : Fin N) : Qi G N (permShift π a c) i = Qi G N c (π i) := by
  unfold Qi permShift
  simp only [rd_add_common]
  exact congrArg (fun s => (N : ℝ)⁻¹ * s)
    (Equiv.sum_comp π (fun k => Qf N (rd G (c (π i)).1 (c k).1)))

/-- `Disc` is invariant under relabelling and common translation. -/
theorem disc_permShift {G : Geometry} {N : ℕ} (A0 : ℝ) (π : Equiv.Perm (Fin N)) (a : Pos)
    (c : Config N) : Disc G N A0 (permShift π a c) ↔ Disc G N A0 c := by
  unfold Disc
  simp only [Qi_permShift, permShift, rd_add_common]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, j, hij, h⟩)
    · exact Or.inl ⟨π i, h⟩
    · exact Or.inr ⟨π i, π j, π.injective.ne hij, h⟩
  · rintro (⟨k, h⟩ | ⟨k, l, hkl, h⟩)
    · exact Or.inl ⟨π.symm k, by simpa using h⟩
    · exact Or.inr ⟨π.symm k, π.symm l, fun e => hkl (by simpa using congrArg π e),
        by simpa using h⟩

/-- `Good` is invariant under relabelling and common translation. -/
theorem good_permShift {ε : ℝ} {G : Geometry} {N : ℕ} {M A : ℝ} (B0 : Pos)
    (π : Equiv.Perm (Fin N)) (a : Pos) (c : Config N) :
    Good ε G N M A B0 (permShift π a c) ↔ Good ε G N M A B0 c := by
  unfold Good
  simp only [Qi_permShift, permShift, rd_add_common]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun k l hkl => ?_, fun k => ?_, fun k => ?_, fun k l m h1' h2' h3' => ?_⟩
    · simpa using h1 (π.symm k) (π.symm l) (fun e => hkl (by simpa using congrArg π e))
    · simpa using h2 (π.symm k)
    · simpa using h3 (π.symm k)
    · simpa using h4 (π.symm k) (π.symm l) (π.symm m)
        (fun e => h1' (by simpa using congrArg π e)) (fun e => h2' (by simpa using congrArg π e))
        (fun e => h3' (by simpa using congrArg π e))
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i j hij => h1 _ _ (π.injective.ne hij), fun i => h2 _, fun i => h3 _,
      fun i j j' a b c' => h4 _ _ _ (π.injective.ne a) (π.injective.ne b) (π.injective.ne c')⟩

/-- The weight of one pair, `U_ij` if the pair is within `R`, else `0`. -/
noncomputable def gW (G : Geometry) (N : ℕ) (c : Config N) (i j : Fin N) : ℝ :=
  if rd G (c i).1 (c j).1 ≤ Rr N then Uij G N (c i).1 (c j).1 else 0

/-- `W_N` as a sum over ordered pairs of `gW`. -/
theorem Wk_eq_gW (G : Geometry) (N : ℕ) (Cs : ℝ) (c : Config N) :
    Wk G N N Cs c = Cs * ∑ i, ∑ j, (if i < j then gW G N c i j else 0) := by
  unfold Wk gW
  simp only [ite_and]

/-- The pair weight is symmetric. -/
theorem gW_comm (G : Geometry) (N : ℕ) (c : Config N) (i j : Fin N) :
    gW G N c j i = gW G N c i j := by
  unfold gW Uij
  rw [rd_comm G (c j).1 (c i).1]

/-- The sum over unordered pairs is twice the sum over ordered pairs. -/
theorem gW_double (G : Geometry) (N : ℕ) (c : Config N) :
    ∑ i, ∑ j, (if i ≠ j then gW G N c i j else 0) =
      2 * ∑ i, ∑ j, (if i < j then gW G N c i j else 0) := by
  have hpt : ∀ i j : Fin N, (if i ≠ j then gW G N c i j else 0) =
      (if i < j then gW G N c i j else 0) + (if j < i then gW G N c i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hswap : ∑ i, ∑ j, (if j < i then gW G N c i j else 0) =
      ∑ i, ∑ j, (if i < j then gW G N c i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gW_comm]
  simp only [hpt, Finset.sum_add_distrib, hswap]
  ring

/-- The unordered-pair sum of a relabelled, shifted configuration. -/
theorem gW_permShift_double (G : Geometry) (N : ℕ) (π : Equiv.Perm (Fin N)) (a : Pos)
    (c : Config N) :
    ∑ i, ∑ j, (if i ≠ j then gW G N (permShift π a c) i j else 0) =
      ∑ i, ∑ j, (if i ≠ j then gW G N c i j else 0) := by
  have hg : ∀ i j, gW G N (permShift π a c) i j = gW G N c (π i) (π j) := by
    intro i j
    unfold gW Uij permShift
    simp only [rd_add_common]
  calc ∑ i, ∑ j, (if i ≠ j then gW G N (permShift π a c) i j else 0)
      = ∑ i, ∑ j, (if π i ≠ π j then gW G N c (π i) (π j) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp
        · rw [if_pos h, if_pos (π.injective.ne h), hg]
    _ = ∑ i, ∑ l, (if π i ≠ l then gW G N c (π i) l else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Equiv.sum_comp π (fun l => if π i ≠ l then gW G N c (π i) l else 0)
    _ = ∑ k, ∑ l, (if k ≠ l then gW G N c k l else 0) :=
        Equiv.sum_comp π (fun k => ∑ l, (if k ≠ l then gW G N c k l else 0))

/-- `W_N` is invariant under relabelling and common translation. -/
theorem Wk_permShift (G : Geometry) (N : ℕ) (Cs : ℝ) (π : Equiv.Perm (Fin N)) (a : Pos)
    (c : Config N) : Wk G N N Cs (permShift π a c) = Wk G N N Cs c := by
  have hd := gW_double G N (permShift π a c)
  rw [gW_permShift_double, gW_double] at hd
  have hS : ∑ i, ∑ j, (if i < j then gW G N (permShift π a c) i j else 0) =
      ∑ i, ∑ j, (if i < j then gW G N c i j else 0) := by linarith
  rw [Wk_eq_gW, Wk_eq_gW, hS]

/-- `cW` is invariant under relabelling and common translation. -/
theorem cW_permShift (N : ℕ) (Cs : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (u : ℝ≥0) (p p' : Samp (UH N) N) (π : Equiv.Perm (Fin N)) (a : Pos)
    (hZ : Zr u p' = permShift π a (Zr u p)) : cW N Cs G Zr u p' = cW N Cs G Zr u p := by
  unfold cW
  rw [hZ, Wk_permShift]

/-- `ζ_1` is invariant when the process is relabelled and translated with the same mark. -/
theorem zeta1_permShift (N : ℕ) (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p p' : Samp (UH N) N) (π : Equiv.Perm (Fin N))
    (a : Pos) (hB : p'.1.2 = p.1.2) (hZ : ∀ t, Zr t p' = permShift π a (Zr t p)) :
    zeta1 N ε A0 A M G Zr p' = zeta1 N ε A0 A M G Zr p := by
  unfold zeta1
  rw [hB, hZ 0, disc_permShift]
  congr 1
  have key : ∀ t : ℝ≥0, ¬ Good ε G N M A p.1.2 (Zr t p') ↔ ¬ Good ε G N M A p.1.2 (Zr t p) := by
    intro t
    rw [hZ t, good_permShift]
  have hfun : ∀ t : ℝ≥0, (⨅ (_ : ¬ Good ε G N M A p.1.2 (Zr t p')), (t : ℝ≥0∞)) =
      ⨅ (_ : ¬ Good ε G N M A p.1.2 (Zr t p)), (t : ℝ≥0∞) := fun t => by
    rw [propext (key t)]
  simp only [hfun]

/-- `A_t` is invariant when the process is relabelled and translated with the same mark. -/
theorem Aint_permShift (ε A0 A M Cs : ℝ) (N : ℕ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (t : ℝ≥0) (p p' : Samp (UH N) N)
    (π : Equiv.Perm (Fin N)) (a : Pos) (hB : p'.1.2 = p.1.2) (hZ : ∀ t, Zr t p' = permShift π a (Zr t p)) :
    Aint N ε A0 A M Cs G Zr t p' = Aint N ε A0 A M Cs G Zr t p := by
  unfold Aint
  rw [zeta1_permShift N ε A0 A M G Zr p p' π a hB hZ]
  simp only [cW_permShift N Cs G Zr _ p p' π a (hZ _)]

end VPFPChaos.Stops
