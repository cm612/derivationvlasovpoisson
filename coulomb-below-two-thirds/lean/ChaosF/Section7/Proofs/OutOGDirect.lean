module

public import ChaosF.Section7.Proofs.OutOGPair
public import ChaosF.Section7.Proofs.PthDirectProjection
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section6.Proofs.PairCapOccupation

/-! # Direct exterior pair impulse under a fine visit -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S6 S7

private theorem out_o_G_projected {a b d r w : ℝ} (hab : a ≤ b)
    (hd : 0 < d) (hr : 0 < r) (hw : 0 < w) {X : ℝ → Pos}
    (hX : ContinuousOn X (Icc a b)) (hR : ∀ t ∈ Icc a b, r ≤ d+‖X t‖)
    (e : Pos) (he : ‖e‖ = 1) (v : ℝ → ℝ) (hv : ContinuousOn v (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt (fun u => inner ℝ e (X u)) (v t) t)
    (hm : ∀ t ∈ Icc a b, w/2 ≤ v t) :
    (∫ t in a..b, ((d+‖X t‖)^2)⁻¹) ≤ 16/(r*w) := by
  let g (t : ℝ) := inner ℝ e (X t)
  let K (t : ℝ) := (1 + |g t|/r) ^ (-(2:ℝ))
  have hg : ContinuousOn g (Icc a b) := continuousOn_const.inner hX
  have hK : ContinuousOn K (Icc a b) :=
    (continuousOn_const.add (hg.abs.div_const r)).rpow_const fun t _ =>
      Or.inl (by positivity : 1 + |g t|/r ≠ 0)
  have hi : ContinuousOn (fun t => ((d+‖X t‖)^2)⁻¹) (Icc a b) :=
    ((continuousOn_const.add hX.norm).pow 2).inv₀
      (fun t _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hd (norm_nonneg (X t))).ne')
  calc
    _ ≤ ∫ t in a..b, (4/r^2)*K t := by
      apply intervalIntegral.integral_mono_on hab (hi.intervalIntegrable_of_Icc hab)
        ((continuousOn_const.mul hK).intervalIntegrable_of_Icc hab)
      intro t ht
      have hp : |g t| ≤ ‖X t‖ := by
        simpa only [g,he,one_mul] using abs_real_inner_le_norm e (X t)
      have hsum : r+|g t| ≤ 2*(d+‖X t‖) := by linarith [hR t ht]
      have hD : 0 < d+‖X t‖ := by positivity
      have hRP : 0 < r+|g t| := by positivity
      calc
        _ ≤ 4/(r+|g t|)^2 := by
          rw [← one_div, div_le_div_iff₀ (pow_pos hD 2) (pow_pos hRP 2)]
          have hh := pow_le_pow_left₀ hRP.le hsum 2
          nlinarith only [hh]
        _ = _ := by
          dsimp [K]
          rw [Real.rpow_neg (by positivity), Real.rpow_two,
            show 1 + |g t|/r = (r+|g t|)/r by field_simp]
          field_simp
    _ = (4/r^2)*∫ t in Icc a b, K t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ ≤ (4/r^2)*(2*r/(w/2)) :=
      mul_le_mul_of_nonneg_left (pi_projection_occupation r (w/2) a b hr
        (half_pos hw) hab g v hder hv hm) (by positivity)
    _ = _ := by field_simp; norm_num

theorem out_o_G_direct (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) :
    ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) → L.Outer →
      ∀ (Z : Config N) (i j : Fin N) (z : ℝ),
        Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
          out_o_G F L b (Z i) (Z j) ≤
            100 * (charge N / (max (rr L) (L.I.pr F.E b (Z i) (Z j)) * spd F L b Z i j)) := by
  obtain ⟨n,hn⟩ := pth_work_scales Cf
  refine ⟨n, ?_⟩
  intro F N L b hN h ⟨A,ho⟩ hO Z i j z hf
  let s := L.I.from' b
  let w := spd F L b Z i j
  let d := rr L
  let r := max d (L.I.pr F.E b (Z i) (Z j))
  let X (t : ℝ) := (F.rel s Z i j t).1
  have hn₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := h.two; omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by have := h.two; omega : 1 ≤ N)
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn₀ _
  have hh := (hn N hN h.two).1
  have hs : 2*Cf*scTau N ≤ scBf N/4 := by
    linarith [show 0 ≤ scRf N/scTau N from div_nonneg (Real.rpow_nonneg hn₀.le _)
      (Real.rpow_nonneg hn₀.le _)]
  have hw : 0 < w := (half_pos hB).trans_le hf.2.1
  have hrad : d = (N:ℝ)^(-0.4989675 : ℝ) := by
    dsimp [d]
    rw [rr, hO.1]
    unfold dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn₀, ← Real.rpow_mul hn₀.le, ← Real.rpow_sub hn₀]
    congr 1
    norm_num [eta]
  have hd : 0 < d := hrad.symm ▸ Real.rpow_pos_of_pos hn₀ _
  have hεd : F.E.ε N ≤ d := by
    rw [hrad]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [h.env.beta.1])
  have hr : 0 < r := hd.trans_le (le_max_left _ _)
  have hstep : Icc L.I.a L.I.b ⊆ Icc F.α F.θ :=
    Icc_subset_Icc ho.start (ho.suffix.trans ho.stop)
  have ht : L.I.InTime F.E.T := ⟨h.ok.start.trans ho.start,ho.order,
    ho.suffix.trans (ho.stop.trans h.ok.stop),ho.len⟩
  have hR (t : ℝ) (ht' : t ∈ Icc L.I.a L.I.b) : r ≤ d+‖X t‖ := by
    refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
    have hp := (ratio_price_min L.I F.E h.env ht h.two b (Z i) (Z j)).2.2.1 t ht'
    refine hp.trans ?_
    change max (F.E.ε N) ‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z j)).1‖ ≤ d+‖X t‖
    dsimp [X, Pred.rel, Pred.path]
    exact max_le (hεd.trans (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left hd.le)
  obtain ⟨e,he,v,hv,hder⟩ := pth_direct_projection F s Z P Bs T pad Cf cf h i j hs hf.2.1
  have hm := out_o_G_projected ho.order hd hr hw
      ((guard_rel_cont s Z P Bs T pad Cf cf h i j).fst.mono hstep) hR e he v (hv.mono hstep)
      (fun t ht' => (hder t (hstep ht')).1) (fun t ht' => (hder t (hstep ht')).2)
  change charge N * (∫ t in L.I.a..L.I.b, ((d+‖X t‖)^2)⁻¹) ≤ 100 * (charge N/(r*w))
  refine (mul_le_mul_of_nonneg_left hm (by unfold charge; positivity)).trans ?_
  have hdw : 0 ≤ charge N/(r*w) := by unfold charge; positivity
  calc
    _ = 16*(charge N/(r*w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hdw

end ChaosF.Proofs
