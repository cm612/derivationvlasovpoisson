module

public import ChaosF.Section7.Proofs.HatTestsVisitProbe
public import ChaosF.Section7.Proofs.HatTestsVisitScales
public import ChaosF.Section7.Proofs.CurShiftDensityBounds
public import ChaosF.Section7.Proofs.ArrVisitTail

/-! # A common confidence event for translated fine-visit bins -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_visit_tail_family (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Bc : ℝ) (mc : ℕ) (hκ : 0 < κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∀ K : Finset (ℝ × ℝ), (K.card : ℝ) ≤ (N:ℝ)^10 →
      (∀ p ∈ K, p.1 ∈ Icc (F.E.ε N) (scRho N) ∧ scBf N / 4 ≤ p.2) →
      ∃ G : Set (Config N × (Fin N → Pos)),
         (MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧
        ∀ q ∈ G, ∀ p ∈ K, q ∉ hatVisitBad (F := F) L χ ((250000/gz 2 N)*(Bc*logScale N^mc)) κ p.1 p.2
          ⌈C * (likelihoodScale N + (N:ℝ)^2*scTau N*p.1^2*p.2^4)⌉₊ := by
  by_cases hCf : 0 ≤ Cf
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h => False.elim (hCf h.env.data.C_pos.le)⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ h => False.elim (hp h.env.data.pad_pos)⟩
  obtain ⟨A,hA,H⟩ := hat_tests_visit_probe Cf hCf
  obtain ⟨D,Dh,hD,hDh,N₁,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨N₂,h₂⟩ := hat_tests_outer_budgets Cf κ A Bc hCf hκ Bs mc
  obtain ⟨N₃,h₃⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N₄,h₄⟩ := signed_incr_absolute_scales
  obtain ⟨N₅,hpoly⟩ := polynomial_paid_by_confidence 10 1 one_pos
  let A₀ := (1024*D*(volume (ball (0:Pos) 1)).toReal*1001) *
    (216*Dh*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*20^2*5^4) * κ^2
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity [coarseMassK_nonneg Cf cf hCf,hCf]
  let C := 1 + A₀*Real.exp (a+2)
  have hC₁ : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hA₀ (Real.exp_nonneg _))
  refine ⟨C,zero_lt_one.trans_le hC₁,N₁+N₂+N₃+N₄+N₅,?_⟩
  intro F N L hn h Λ hOut K hK hpar
  obtain ⟨hhat,hprob,_,hdom,hcap,hzero,hunit⟩ := hden F N L.I.a (by omega) h
  obtain ⟨hK₀,hrow,hrR,hsmall,hshift,hshiftR,hshiftV,hsize⟩ := h₂ N (by omega) h.two L hOut.2.1
  obtain ⟨_,_,_,hexp,hgeom,hd,hs,_,hRbf,hτ₁,hτpad,hτsmall,hRτ,_,_,_,_,_,_⟩ :=
    h₃ N (by omega) F.E.β h.env.beta
  have hΓ := (h₄ N (by omega) h.two).2.1
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hfast : 0 < scBf N := Real.rpow_pos_of_pos hn₀ _
  have hτs : scTau N ≤ min 1 (pad/2) := le_min (by linarith) hτpad
  let μ := curJointLaw F N L.I.a
  let p := likelihoodScale N
  let R₀ := (250000/gz 2 N)*(Bc*logScale N^mc)
  let f (x : ℝ × ℝ) := (N:ℝ)^2*scTau N*x.1^2*x.2^4
  let k (x : ℝ × ℝ) := ⌈C*(p+f x)⌉₊
  let X (x : ℝ × ℝ) := hatVisitBad (F := F) L χ R₀ κ x.1 x.2 (k x)
  let E := ⋃ x ∈ K, X x
  let G := (toMeasurable μ E)ᶜ
  have hXi (x : ℝ × ℝ) (hx : x ∈ K) :
      μ (X x) ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    have hz : 0 < x.1 := (show 0 < F.E.ε N from Real.rpow_pos_of_pos hn₀ _).trans_le (hpar x hx).1.1
    have hU := (hpar x hx).2
    have hxR : 2*(κ*x.1) ≤ scRf N/2 := by nlinarith [(hpar x hx).1.2]
    have hUsize := hsize.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by norm_num)) hτ.le)
    have H' := H L χ P hP Bs T pad cf hχ h hOut.1 hOut.2.1 hτ hτs hR hRτ hsmall hexp hgeom
      κ x.1 hκ hz hxR hd (hs.trans (by linarith)) hRbf R₀ hK₀ hrow hΓ hshift hshiftR hshiftV
      hτpad (hτsmall.trans (by norm_num)) x.2 hU hUsize D Dh hD.le hDh.le hhat hdom hprob hcap hzero hunit (k x)
    have hf : 0 ≤ f x := by unfold f; positivity
    have hp₀ : 0 < p := Real.rpow_pos_of_pos hn₀ _
    have hk : C*(p+f x) ≤ (k x:ℝ) := Nat.le_ceil _
    have hpk : p ≤ (k x:ℝ) :=
      ((le_add_of_nonneg_right hf).trans (le_mul_of_one_le_left (by positivity) hC₁)).trans hk
    have hk₀ : 0 < k x := by exact_mod_cast hp₀.trans_le hpk
    have hsize' : (A₀*f x)*Real.exp (a+1+1) ≤ (k x:ℝ) := calc
      _ = (A₀*Real.exp (a+2))*f x := by rw [show a+1+1 = a+2 by ring]; ring
      _ ≤ C*f x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hf
      _ ≤ C*(p+f x) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp₀.le) (by linarith)
      _ ≤ _ := hk
    refine H'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact (tube_factorial_exponential (A₀*f x) (a+1) (mul_nonneg hA₀ hf) (k x) hk₀ hsize').trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpk (by linarith)))
  refine ⟨G,⟨(measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · change μ (toMeasurable μ E)ᶜᶜ ≤ _
    rw [compl_compl,measure_toMeasurable]
    calc
      μ E ≤ ∑ x ∈ K, μ (X x) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ K, ENNReal.ofReal (Real.exp (-(a+1)*p)) := Finset.sum_le_sum hXi
      _ = ENNReal.ofReal ((K.card:ℝ)*Real.exp (-(a+1)*p)) := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp p*Real.exp (-(a+1)*p)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hK.trans (by simpa only [one_mul] using hpoly N (by omega))) (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro q hq x hx hbad
    exact hq (subset_toMeasurable μ E (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hbad⟩⟩))

end ChaosF.Proofs
