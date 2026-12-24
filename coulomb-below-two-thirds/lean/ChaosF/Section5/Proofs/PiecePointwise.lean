module
public import ChaosF.Section5.Proofs.PieceKernelMass
public import RepulsiveChaos.Likelihood.ShellProof

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter RepulsiveChaos
open scoped ENNReal

/-- Triangle comparison of pair differences: no absolute position or
velocity enters the bound. -/
lemma piece_pair_shift {V : Type*} [NormedAddCommGroup V] (a b x y : V) (d : ℝ)
    (hx : ‖x-a‖ ≤ d) (hy : ‖y-b‖ ≤ d) :
    ‖a-b‖ ≤ ‖x-y‖+2*d ∧ ‖x-y‖ ≤ ‖a-b‖+2*d := by
  have h (a b x y : V) (hx : ‖a-x‖≤d) (hy : ‖y-b‖≤d) :
      ‖a-b‖ ≤ ‖x-y‖+2*d := by
    rw [show a-b=(a-x)+(x-y)+(y-b) by abel]
    linarith [norm_add_le ((a-x)+(x-y)) (y-b),norm_add_le (a-x) (x-y)]
  exact ⟨h a b x y (by rwa [norm_sub_rev]) hy,h x y a b hx (by rwa [norm_sub_rev])⟩

/-- Pointwise raw shell score on displaced marks: enlarge the original
position ball to 12r, retain the original relative velocity and pay only
the scaled displacement ell. -/
theorem piece_raw_pointwise {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (r ell B : ℝ) (hr : 0 ≤ r) (he : 0 ≤ ell) (hB : 0 ≤ B)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x,2*r < ‖x‖ → K x=0)
    (a b x y : Phase) (hx : ‖x.1-a.1‖≤5*r) (hy : ‖y.1-b.1‖≤5*r)
    (hvx : ‖x.2-a.2‖ ≤ 3*ell) (hvy : ‖y.2-b.2‖ ≤ 3*ell) :
    ‖pairScore f K s x y‖ ≤ 6*C*B*
      (if ‖a.1-b.1‖ ≤ 12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) := by
  have hC := hf.C_pos.le
  have hpos := piece_pair_shift a.1 b.1 x.1 y.1 (5*r) hx hy
  have hvel := piece_pair_shift a.2 b.2 x.2 y.2 (3*ell) hvx hvy
  by_cases hhit : ‖x.1-y.1‖ ≤ 2*r
  · have hbig : ‖a.1-b.1‖ ≤ 12*r := by linarith [hpos.1]
    rw [if_pos hbig]
    have hscore0 : ‖score f s x-score f s y‖ ≤ 2*C :=
      (norm_sub_le _ _).trans (by linarith [(score_E_bounds hf hs x).1,(score_E_bounds hf hs y).1])
    have hscore1 : ‖score f s x-score f s y‖ ≤ C*(2*r+‖a.2-b.2‖+6*ell) := by
      apply (shell_score_lip hf hs x y).trans
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
      apply max_le <;> linarith [norm_nonneg (a.2-b.2),hvel.2]
    have hscore : ‖score f s x-score f s y‖ ≤ 6*C*(ell+min 1 (r+‖a.2-b.2‖)) := by
      rcases le_or_gt (r+‖a.2-b.2‖) 1 with h | h
      · rw [min_eq_right h]
        nlinarith [mul_nonneg hC hr,mul_nonneg hC (norm_nonneg (a.2-b.2))]
      · rw [min_eq_left h.le]
        nlinarith [mul_nonneg hC he]
    unfold pairScore
    apply (norm_inner_le_norm _ _).trans
    calc
      _ ≤ (6*C*(ell+min 1 (r+‖a.2-b.2‖)))*B :=
        mul_le_mul hscore (hK _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · unfold pairScore
    rw [hSupp _ (not_le.mp hhit),inner_zero_right,norm_zero]
    exact mul_nonneg (by positivity) (by split <;> positivity)

/-- Add the two exact centring projections to the raw score majorant. -/
theorem piece_centred_pointwise {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x,K (-x) = -K x)
    (r ell B M : ℝ) (hr : 0 ≤ r) (he : 0 ≤ ell) (hB : 0 ≤ B) (hM0 : 0 ≤ M)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x,2*r < ‖x‖ → K x=0)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c*‖v‖)) ≤ ENNReal.ofReal M)
    (a b x y : Phase) (hx : ‖x.1-a.1‖≤5*r) (hy : ‖y.1-b.1‖≤5*r)
    (hvx : ‖x.2-a.2‖ ≤ 3*ell) (hvy : ‖y.2-b.2‖ ≤ 3*ell) :
    ‖centredScore f K s x y‖ ≤ 6*C*B*
      (if ‖a.1-b.1‖ ≤ 12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) +
        (16*C^2*M*sp_C0)*B*r^3 := by
  have hC := hf.C_pos.le
  have hsp := sp_C0_nonneg
  have hraw := piece_raw_pointwise hf.toRepulsive hs K r ell B hr he hB hK hSupp a b x y hx hy hvx hvy
  have hproj (z : Phase) : ‖inner ℝ (score f s z) (forceMean K f s z.1)‖ ≤ C*(B*(C*M*sp_C0*(2*r)^3)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (score_E_bounds hf.toRepulsive hs z).1
      (piece_forceMean_bound hf hs K hKm (2*r) B M (by positivity) hB hM0 hK hSupp hM _) (norm_nonneg _) hC)
  rw [centred_eq hf.toRepulsive hs K hKm hKodd B hK]
  calc
    _ ≤ ‖pairScore f K s x y-inner ℝ (score f s x) (forceMean K f s x.1)‖+
        ‖inner ℝ (score f s y) (forceMean K f s y.1)‖ := norm_sub_le _ _
    _ ≤ _ := by nlinarith [norm_sub_le (pairScore f K s x y) (inner ℝ (score f s x) (forceMean K f s x.1)),hproj x,hproj y]

end ChaosF.Proofs
