module
public import ChaosF.Section5.Proofs.PieceKernelMass
public import RepulsiveChaos.Likelihood.ShellProof
public import ChaosF.Gen.KernelShell
public import ChaosF.Gen.KernelRows
public import ChaosF.Gen.KernelVel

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

/-- Pointwise raw pair kernel on displaced marks: enlarge the original
position ball to 12r, retain the original relative velocity and pay only
the scaled displacement ell. -/
theorem piece_raw_pointwise {T pad Cs : ℝ} {vel : ℝ → Phase → Pos} (hV : VelData T pad Cs vel)
    {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (r ell B : ℝ) (hr : 0 ≤ r) (he : 0 ≤ ell) (hB : 0 ≤ B)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x,2*r < ‖x‖ → K x=0)
    (a b x y : Phase) (hx : ‖x.1-a.1‖≤5*r) (hy : ‖y.1-b.1‖≤5*r)
    (hvx : ‖x.2-a.2‖ ≤ 3*ell) (hvy : ‖y.2-b.2‖ ≤ 3*ell) :
    ‖pairS vel K s x y‖ ≤ 6*Cs*B*
      (if ‖a.1-b.1‖ ≤ 12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) := by
  have hC := hV.C_nonneg hs
  have hpos := piece_pair_shift a.1 b.1 x.1 y.1 (5*r) hx hy
  have hvel := piece_pair_shift a.2 b.2 x.2 y.2 (3*ell) hvx hvy
  by_cases hhit : ‖x.1-y.1‖ ≤ 2*r
  · have hbig : ‖a.1-b.1‖ ≤ 12*r := by linarith [hpos.1]
    rw [if_pos hbig]
    have hscore0 : ‖vel s x-vel s y‖ ≤ 2*Cs :=
      (norm_sub_le _ _).trans (by linarith [hV.norm_le hs x,hV.norm_le hs y])
    have hscore1 : ‖vel s x-vel s y‖ ≤ Cs*(2*r+‖a.2-b.2‖+6*ell) := by
      apply (hV.lip hs x y).trans
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
      apply max_le <;> linarith [norm_nonneg (a.2-b.2),hvel.2]
    have hscore : ‖vel s x-vel s y‖ ≤ 6*Cs*(ell+min 1 (r+‖a.2-b.2‖)) := by
      rcases le_or_gt (r+‖a.2-b.2‖) 1 with h | h
      · rw [min_eq_right h]
        nlinarith [mul_nonneg hC hr,mul_nonneg hC (norm_nonneg (a.2-b.2))]
      · rw [min_eq_left h.le]
        nlinarith [mul_nonneg hC he]
    unfold pairS
    apply (norm_inner_le_norm _ _).trans
    calc
      _ ≤ (6*Cs*(ell+min 1 (r+‖a.2-b.2‖)))*B :=
        mul_le_mul hscore (hK _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · unfold pairS
    rw [hSupp _ (not_le.mp hhit),inner_zero_right,norm_zero]
    exact mul_nonneg (by positivity) (by split <;> positivity)

/-- Add the two exact centring projections (and their mean) to the raw majorant. -/
theorem piece_centred_pointwise {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {vel : ℝ → Phase → Pos}
    (hf : ChaosData T pad C c f) (hV : VelData T pad Cs vel) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x,K (-x) = -K x)
    (r ell B M : ℝ) (hr : 0 ≤ r) (he : 0 ≤ ell) (hB : 0 ≤ B) (hM0 : 0 ≤ M)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x,2*r < ‖x‖ → K x=0)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c*‖v‖)) ≤ ENNReal.ofReal M)
    (a b x y : Phase) (hx : ‖x.1-a.1‖≤5*r) (hy : ‖y.1-b.1‖≤5*r)
    (hvx : ‖x.2-a.2‖ ≤ 3*ell) (hvy : ‖y.2-b.2‖ ≤ 3*ell) :
    ‖centredS vel f K s x y‖ ≤ 6*Cs*B*
      (if ‖a.1-b.1‖ ≤ 12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) +
        (48*Cs*C*M*sp_C0)*B*r^3 := by
  have hC := hf.C_pos.le
  have hsp := sp_C0_nonneg
  have hCs := hV.C_nonneg hs
  have hraw := piece_raw_pointwise hV hs K r ell B hr he hB hK hSupp a b x y hx hy hvx hvy
  have hIM : ∫ v : Pos, Real.exp (-(c*‖v‖)) ≤ M := by
    have hfun : (fun v : Pos => Real.exp (-(c*‖v‖))) = fun v => Real.exp (-c*‖v‖) :=
      funext fun v => by rw [neg_mul]
    rw [hfun, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => (Real.exp_pos _).le)
      (by fun_prop : Continuous fun v : Pos => Real.exp (-c*‖v‖)).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 hM
  have hproj (z : Phase) : ‖projS vel f K s z‖ ≤ 16*Cs*(B*(C*M*sp_C0*r^3)) := by
    rw [gen_projS_eq hf.toDensData hV hs K hKm B hK z]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖inner ℝ (vel s z) (forceMean K f s z.1)‖ ≤ Cs*(B*(C*M*sp_C0*(2*r)^3)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hV.norm_le hs z)
        (piece_forceMean_bound hf hs K hKm (2*r) B M (by positivity) hB hM0 hK hSupp hM _)
        (norm_nonneg _) hCs)
    have h2 : ‖velMean vel f K s z.1‖ ≤ Cs*(B*(C*M*sp_C0*(2*r)^3)) :=
      (gen_velMean_piece_bound hf.toDensData hV hs K hKm (2*r) B (by positivity) hB hK hSupp z.1).trans (by gcongr)
    have e : Cs*(B*(C*M*sp_C0*(2*r)^3)) = 8*Cs*(B*(C*M*sp_C0*r^3)) := by ring
    linarith
  have hmean : ‖projMeanS vel f K s‖ ≤ 16*Cs*(B*(C*M*sp_C0*r^3)) := by
    haveI := gen_markLaw_prob hf.toDensData hs
    unfold projMeanS
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hproj)).trans (by simp)
  rw [gen_centred_eq_pieces vel f K hKodd s x y]
  have h4 := (norm_add_le (pairS vel K s x y - projS vel f K s x - projS vel f K s y) (projMeanS vel f K s)).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  nlinarith [h4, hraw, hproj x, hproj y, hmean]

/-- The mean of the centring projection is bounded by the pointwise projection bound (probability measure). -/
theorem piece_projMean_bound {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {vel : ℝ → Phase → Pos}
    (hf : ChaosData T pad C c f) (hV : VelData T pad Cs vel) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (r B : ℝ) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x, 2*r < ‖x‖ → K x = 0) :
    ‖projMeanS vel f K s‖ ≤ 16*Cs*(B*(C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*sp_C0*r^3)) := by
  have hCs := hV.C_nonneg hs
  have hsp := sp_C0_nonneg
  have hdens := hf.toDensData
  set I := ∫ v : Pos, Real.exp (-(c*‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hint : Integrable (fun v : Pos => Real.exp (-(c*‖v‖))) := gen_exp_integrable hf.c_pos
  have hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c*‖v‖)) ≤ ENNReal.ofReal I := by
    have hfun' : ∀ v : Pos, Real.exp (-c*‖v‖) = Real.exp (-(c*‖v‖)) := fun v => by rw [neg_mul]
    refine le_of_eq ?_
    simp_rw [hfun']
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => (Real.exp_pos _).le)).symm
  have hproj (z : Phase) : ‖projS vel f K s z‖ ≤ 16*Cs*(B*(C*I*sp_C0*r^3)) := by
    rw [gen_projS_eq hdens hV hs K hKm B hK z]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖inner ℝ (vel s z) (forceMean K f s z.1)‖ ≤ Cs*(B*(C*I*sp_C0*(2*r)^3)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hV.norm_le hs z)
        (piece_forceMean_bound hf hs K hKm (2*r) B I (by positivity) hB hI0 hK hSupp hM _)
        (norm_nonneg _) hCs)
    have h2 : ‖velMean vel f K s z.1‖ ≤ Cs*(B*(C*I*sp_C0*(2*r)^3)) :=
      gen_velMean_piece_bound hdens hV hs K hKm (2*r) B (by positivity) hB hK hSupp z.1
    have e2 : Cs*(B*(C*I*sp_C0*(2*r)^3)) = 8*Cs*(B*(C*I*sp_C0*r^3)) := by ring
    have e1 : Cs*(B*(C*I*sp_C0*(2*r)^3)) = 8*Cs*(B*(C*I*sp_C0*r^3)) := by ring
    linarith
  haveI := gen_markLaw_prob hdens hs
  unfold projMeanS
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hproj)).trans (by simp)

end ChaosF.Proofs
