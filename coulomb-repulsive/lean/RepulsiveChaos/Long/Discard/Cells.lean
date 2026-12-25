module
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.Discard.Basics
public import RepulsiveChaos.Long.End.Log
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
variable {n : ℕ}

/-- The cell predicates of `cleanLong` (clauses 2-4), indexed by anchor `i`, scale index `jS` and cell index `c`. -/
def cellBoundary (H s : ℝ) (jS c : ℤ) : Prop :=
  ¬ (longCellExtended (heightUnit jS) c ⊆ Icc 0 (H * s))

def cellExterior (p : StressParams) (a : StressPaths n) (H s : ℝ) (i : Fin n) (jS c : ℤ) : Prop :=
  longCellExtended (heightUnit jS) c ⊆ Icc 0 (H * s) ∧
    negativeLimit p < ∫ u in longCellExtended (heightUnit jS) c, ‖a.f (u / H) i‖ / H ^ 2

def cellRapid (p : StressParams) (a : StressPaths n) (H s : ℝ) (i : Fin n) (jS c : ℤ) : Prop :=
  longCellExtended (heightUnit jS) c ⊆ Icc 0 (H * s) ∧
    obsKappa < 2 * ell p H * heightUnit jS / tentEta p * ∫ u in longCellExtended (heightUnit jS) c, fastObsM a H u i

/-- Index set of cells at a scale `1 ≤ jS ≤ J0` whose core `[c·cl, (c+1)·cl)` meets the prefix `[0, H s]`. -/
def prefixCell (H s : ℝ) (J0 : ℝ) (x : ℤ × ℤ) : Prop :=
  1 ≤ x.1 ∧ (x.1 : ℝ) ≤ J0 ∧
    (Ico ((x.2 : ℝ) * cellLength (heightUnit x.1)) (((x.2 : ℝ) + 1) * cellLength (heightUnit x.1)) ∩ Icc 0 (H * s)).Nonempty

/-- (DB1) Case split (logic): a long passage that is not clean either has `∫_e (‖acc_i‖ + ‖acc_j‖) > 1` or some `t ∈ e` has a bad cell
(boundary, exterior or rapid) at `(heightIndex h(t), longCellIndex U t)`. Unfold `cleanLong`, `longCellIndex`, `heightUnit`. -/
theorem not_clean_cases {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (i j : Fin n) (e : ℝ × ℝ)
    (h : ¬ cleanLong p a H s i j e) :
    (1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖) ∨
    ∃ t ∈ Icc e.1 e.2,
      let jS := heightIndex (tentHeight p a H s t i)
      let c := longCellIndex (heightUnit jS) t
      cellBoundary H s jS c ∨ cellExterior p a H s i jS c ∨ cellRapid p a H s i jS c := by
  by_cases hA : (∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖) ≤ 1
  · right
    unfold cleanLong at h
    have h' : ¬ ∀ t ∈ Icc e.1 e.2,
        let U := heightUnit (heightIndex (tentHeight p a H s t i))
        let E := longCellExtended U (longCellIndex U t)
        E ⊆ Icc 0 (H*s) ∧
        (∫ u in E, ‖a.f (u/H) i‖/H^2) ≤ negativeLimit p ∧
        2*ell p H*U/tentEta p*(∫ u in E, fastObsM a H u i) ≤ obsKappa :=
      fun hh => h ⟨hA,hh⟩
    push_neg at h'
    obtain ⟨t,ht,ht'⟩ := h'
    refine ⟨t,ht,?_⟩
    dsimp at ht' ⊢
    unfold cellBoundary cellExterior cellRapid
    by_cases hS : longCellExtended (heightUnit (heightIndex (tentHeight p a H s t i)))
      (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t) ⊆ Icc 0 (H*s)
    · right
      by_cases hE : (∫ u in longCellExtended (heightUnit (heightIndex (tentHeight p a H s t i)))
         (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t), ‖a.f (u/H) i‖/H^2) ≤ negativeLimit p
      · right
        refine ⟨hS,lt_of_not_ge ?_⟩
        exact fun hR => ht' ⟨hS,hE,hR⟩
      · exact Or.inl ⟨hS,lt_of_not_ge hE⟩
    · exact Or.inl hS
  · exact Or.inl (lt_of_not_ge hA)

/-- (DB3) Small cells: `η/U² ≤ 4 k ell` for `U ≥ ½ √(η/(k ell))`; hence the bound of the scales/cells used.  Pure arithmetic for the index set:
`∑'_{x} [prefixCell H s J0 x ∧ Q x] ofReal(η/U_x²) ≤ ofReal (4 k ell) · #{x : prefixCell ∧ Q x}` whenever `Q x` forces `heightUnit x.1 ≥ ½ √(η/(k ell))`. -/
theorem small_cell_weight (η ell : ℝ) (k : ℝ) (hk : 0 < k) (hell : 0 < ell) (hη : 0 < η) (H s J0 : ℝ) (Q : ℤ × ℤ → Prop)
    (hQ : ∀ x, prefixCell H s J0 x → Q x → (1 / 2) * Real.sqrt (η / (k * ell)) ≤ heightUnit x.1) :
    (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q x then ENNReal.ofReal (η / (heightUnit x.1) ^ 2) else 0) ≤
      ENNReal.ofReal (4 * k * ell) * ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q x then (1 : ℝ≥0∞) else 0 := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases h : prefixCell H s J0 x ∧ Q x
  · simp only [if_pos h,mul_one]
    exact ENNReal.ofReal_le_ofReal (small_cell_weight_scalar η ell k (heightUnit x.1) hk hell hη (hQ x h.1 h.2))
  · simp [h]


end RepulsiveChaos
