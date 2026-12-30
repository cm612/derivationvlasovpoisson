module

public import RieszChaos.ProofsB.Cut.ScoreFamily

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

/-- Signed disjoint blocks evaluated on the actual symbol, including the
regularized family. Unit multiplier normalization suffices by multilinearity. -/
noncomputable def cut_block_value (D : CutTrial) (n : ℕ) {N : ℕ}
    (b : SignBlock N) (s u : ℝ) (Z : Config N) : ℝ :=
  match b with
  | .pair i j _ => cut_raw D n N s i j u Z
  | .triple i j k _ _ _ Θ => Θ (Z i) (Z k) * cut_raw D n N s i j u Z

def cut_signed_at (D : CutTrial) : Prop :=
  ∀ r : ℕ, r ≤ 64 →
  cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r)
    fun n N s B => ∀ blocks : Fin r → SignBlock N,
      SignBlocksDisjoint blocks → (∀ e, (blocks e).valid) →
      (∀ e, ∀ z w, |(blocks e).multiplier z w| ≤
        if (blocks e).isTriple then switchS D.row N z w else 1) →
      ∀ u : Fin r → ℝ, (∀ e, u e ∈ Icc 0 (signH D.row N)) →
      let X := fun Z => ∏ e, cut_block_value D n (blocks e) s (u e) Z
      Integrable X (productLaw (D.F N) s N) ∧
        |∫ Z, X Z ∂productLaw (D.F N) s N| ≤ B * signM D.row N ^ signTripleCount blocks

def cut_transport_at (D : CutTrial) : Prop :=
  cut_uniform D (S11.transcostBound D.row) fun n N s B =>
    cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s ≤ B

def cut_signed_rows : Prop := ∀ D, cut_signed_at D
def cut_transport_rows : Prop := ∀ D, cut_transport_at D

def cut_is_score (D : CutTrial) : Prop :=
  StrongProfile D.α D.T D.g ∧ (∀ N, D.F N = D.g) ∧ ∀ N, D.a N = velocityScore D.g

/-- The clamped-flow score case of the transport estimate specializes
directly, without an extra estimate on the time boundary. -/
theorem cut_transport_score (h : cut_transcost_input) (D : CutTrial)
    (hD : cut_is_score D) : cut_transport_at D := by
  obtain ⟨k,_,H⟩ := h D.hα hD.1 D.row D.hrow D.hd D.χ D.hχ
  unfold cut_transport_at cut_uniform
  filter_upwards [eventually_ge_atTop k] with n hn
  intro η hη
  obtain ⟨C,hC,hN⟩ := H n hn D.flow D.clamped η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hN] with N hNN
  intro s hs
  rw [hD.2.1 N, hD.2.2 N]
  exact hNN s hs

end RieszChaos.ProofsB
