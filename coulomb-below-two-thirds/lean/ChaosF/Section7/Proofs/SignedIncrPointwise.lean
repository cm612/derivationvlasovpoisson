module

public import ChaosF.Section7.Proofs.SignedIncrTemporalCap

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Pointwise cap for the increment: the two work integrals each cost
q/ε, regardless of the sign of their difference. -/
theorem signed_incr_pointwise_from_geometry {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) (hε : 0<F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρ : scRho N ≤ scRf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 4*scRf N ≤ scBf N)
    (hgeom : F.mult L.I.a Z i j≠0 →
      ∀ t∈Icc L.I.b L.T', let U := Uhat F L χ Zh Z
        ‖shiftQ F L U Z i j t‖+‖shiftQ F L U Z j i t‖ ≤ scRf N ∧
        ‖signedIncrShiftVel (F:=F) L U Z i j t‖+‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ scBf N/4) :
    |incr F L χ Zh Z i j| ≤ 128*Cf*(2+max 0 (Bs 0))*sStar2 F.E N := by
  let s := L.I.a
  let U := Uhat F L χ Zh Z
  let J := Icc L.I.b L.T'
  let g := F.mult s Z i j*F.mark s Z L.Em i j
  let Y := ypos F L false Z i j
  let Q := Qhat F L χ Zh Z i j
  let W := fun y => F.workAt s Z y J i j
  have hC : 0 ≤ Cf := h.env.data.C_pos.le
  have hC' : 0 ≤ sStar2 F.E N := by exact div_nonneg (by unfold charge; positivity) hε.le
  by_cases hm : F.mult s Z i j=0
  · unfold incr
    rw [hm,zero_mul,zero_mul,abs_zero]
    positivity
  have hp := signed_incr_shifted_work_cap L χ Zh Z P Bs T pad Cf cf h hP hL i j hε heρ hρ hs hspace
  have hA := hp 0 0 (by norm_num) (by norm_num)
    (fun t ht => (hgeom hm t ht).1) (fun t ht => (hgeom hm t ht).2)
  have hB := hp 1 (-1) (by norm_num) (by norm_num)
    (fun t ht => (hgeom hm t ht).1) (fun t ht => (hgeom hm t ht).2)
  change |W (fun t => Y t+(0 • shiftQ F L U Z i j t+0 • shiftQ F L U Z j i t))| ≤ _ at hA
  change |W (fun t => Y t+(1 • shiftQ F L U Z i j t+(-1:ℝ) • shiftQ F L U Z j i t))| ≤ _ at hB
  simp only [zero_smul,add_zero] at hA
  simp only [one_smul,neg_smul,one_smul,←sub_eq_add_neg] at hB
  have hB' : |W (fun t => Y t+Q t)| ≤ 64*Cf*(2+max 0 (Bs 0))*sStar2 F.E N := hB
  have hg : g∈Icc (0:ℝ) 1 := signed_incr_weight_unit L Z hL hP i j
  change |g*(W (fun t => Y t+Q t)-W Y)| ≤ _
  rw [abs_mul,abs_of_nonneg hg.1]
  calc
    _ ≤ |W (fun t => Y t+Q t)-W Y| := mul_le_of_le_one_left (abs_nonneg _) hg.2
    _ ≤ |W (fun t => Y t+Q t)|+|W Y| := abs_sub _ _
    _ ≤ _ := (add_le_add hB' hA).trans_eq (by ring)

end ChaosF.S7
