module

public import ChaosF.Section7.Proofs.OutOProbe
public import ChaosF.Section7.Proofs.OutOHatClass

/-! # Trimming conditional pair prices for translated suffix visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

def out_o_hat_Test {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (J O : Finset (Fin N)) (κ C : ℝ) (g : (Fin 2 → Phase) → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ S : Finset (Fin 2 → Fin N),
    (∀ e ∈ S, ∀ i, e i ∉ O ∧ e i ∉ J) →
    (∀ e ∈ S, Function.Injective e ∧ Fine F L b Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      arr_rep_speed F L b (n:=0) (4*logScale N^2) (fun j => Z (e j)) ∧
      g (fun j => Z (e j)) ≤ (N:ℝ)^6) →
    ∀ D : ℕ, (∀ i, (S.filter fun e => ∃ j, e j = i).card ≤ D) →
      ∑ e ∈ S, g (fun j => Z (e j)) ≤
        S.card*((N:ℝ)^10)⁻¹ + C*(z/scRf N)^2*M*D

theorem out_o_hat_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hclass₀ : out_o_hat_Class P Bs T pad Cf cf κ χ) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → (∃ C, OutRestart P F L C) →
      ∀ (J : Finset (Fin N)) (g G : Config N → (Fin 2 → Phase) → ℝ) (M : ℝ),
      out_o_Envelope F L false J G M →
      (∀ X w (ξ : Pos), ‖ξ‖ ≤ 3 →
        g X w ≤ G X (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
            out_o_hat_Test F L false Z (arr_hat_y F L χ Zh Z) J O κ (A*logScale N^m) (g Z) M := by
  obtain ⟨C,hC,m,N₁,hclass⟩ := hclass₀ a ha 10 256 2
  obtain ⟨N₃,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨N₄,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₅,hscale⟩ := arr_probe_scales Cf 1 one_pos Bs
  refine ⟨512*(C+C),by positivity,m+1,N₁+N₃+N₄+N₅+3,?_⟩
  intro F N L hN h ho J g H M hm hshift
  have hok := ho.choose_spec.1
  obtain ⟨R,hR,hR',hr,hcover⟩ := arr_positive_grid (N:=N) (by omega)
  have hlog := tcl_log_ge_one N (by omega)
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hu : Real.log N ≤ l := Real.log_le_log hn (by linarith : (N:ℝ) ≤ 2*N)
  have hM := hm.1
  have hw := hwin N (by omega) F _ h
  have hp : scTau N < pad := by linarith [(hpad F N _ (by omega) h).1,h.env.data.pad_pos]
  have hs := arr_rep_setup (b:=false) hw hok hp
  obtain ⟨hexp,_,_,_,_,hrf⟩ := hscale N (by omega) h.two
  have hQ := arr_rep_speed_meas (n:=0) hs (8*logScale N^2)
  let ι := ↥R
  have hcard : (Fintype.card ι : ℝ) ≤ 256 * Real.log N ^ 2 := by
    simp only [ι,Fintype.card_coe]
    exact hR.trans (by nlinarith)
  have hpoly : (Fintype.card ι : ℝ) ≤ (N:ℝ)^10 := by
    have hn' : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    have hk : 256 ≤ (N:ℝ)^8 := le_trans (by norm_num : (256:ℝ) ≤ 3^8)
      (pow_le_pow_left₀ (by norm_num) hn' _)
    have hu' : Real.log N ≤ (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos hn]
    exact hcard.trans ((mul_le_mul hk (pow_le_pow_left₀ (by linarith) hu' _) (sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  let Q (r : ℝ) (X : Config N) (w : Fin 2 → Phase) :=
    arr_rep_speed F L false (n:=0) (4*logScale N^2) w ∧ r ≤ g X w
  let Q' (r : ℝ) (X : Config N) (w : Fin 2 → Phase) :=
    arr_rep_speed F L false (n:=0) (8*logScale N^2) w ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (H X w)
  have hgood := hclass F N L (by omega) h ho ι hpoly hcard J (fun p => Q p.val)
    (fun p => Q' p.val) (fun p => M/p.val) (by
    intro p
    have hpr := hr _ p.property
    refine ⟨?_,?_,?_,div_nonneg hM hpr.le,out_o_mark hm _ hpr⟩
    · exact (hQ.preimage measurable_snd).inter
        (measurableSet_le measurable_const hm.2.1.ennreal_ofReal)
    · intro X Y he
      unfold Q'
      rw [hm.2.2.1 X Y he]
    intro X w ξ hξ hw
    refine ⟨?_,?_⟩
    · have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hB : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
      have hU : scBf N/4 ≤ 2*logScale N^2 := by nlinarith [st_logScale_one h.two]
      have hshift := arr_visit_speed_shift P Bs T pad Cf cf _ h hexp hrf
        (2*logScale N^2) hU w ξ hξ (hw.1.trans_eq (by ring))
      exact hshift.trans_eq (by ring)
    · exact ENNReal.ofReal_le_ofReal (hw.2.trans (hshift X w ξ hξ)))
  refine arr_hat_mono hgood ?_
  intro Zh ξ hgood'
  let Z := shift Zh ξ
  obtain ⟨O,hO,hO'⟩ := hgood'
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle : Real.log N ≤ l^(m+1) :=
    hu.trans (by rw [pow_succ]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl))
  refine ⟨O,hO.trans ?_,?_⟩
  · have hu' : (Real.log N)^m ≤ l^(m+1) :=
      (pow_le_pow_left₀ (by linarith) hu _).trans (pow_le_pow_right₀ hl (by omega))
    change _ ≤ 512*(C+C)*l^(m+1)*_
    have hle' : C ≤ 512*(C+C) := by nlinarith
    gcongr
  intro z hz S havoid hf d hdeg
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  obtain ⟨z',hz',hz₁,hz₂⟩ := tut_shell F.E N hε z hz
  let w (e : Fin 2 → Fin N) := g Z fun j => Z (e j)
  let K := C*((z'/scRf N)^2*M)*d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine (arr_positive_sum S R w _ K (by positivity : 0 ≤ ((N:ℝ)^10)⁻¹) hK
    (fun _ he => (hr _ he).le) (fun e he hw => hcover _ ⟨hw,(hf e he).2.2.2⟩) ?_).trans ?_
  · intro x hx
    let R' := S.filter fun e => x ≤ w e
    have hsub : R' ⊆ S := Finset.filter_subset _ _

    have hcount := hO' ⟨x,hx⟩ z' hz' R' (fun e he i => havoid e (hsub he) i)
      (by
        intro e he
        obtain ⟨hi,hfine,hspeed,_⟩ := hf e (hsub he)
        exact ⟨hi,
          (tut_shell_fine F N L false Z κ hκ.le _ z z' hz₀ _ hz₁ hz₂ _ _).1 hfine,
          hspeed,(Finset.mem_filter.mp he).2⟩) d
      (fun v => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v))
    have hx' := hr x hx
    refine (mul_le_mul_of_nonneg_left hcount hx'.le).trans_eq ?_
    change x*(C*((z'/scRf N)^2*(M/x))*d) = C*((z'/scRf N)^2*M)*d
    field_simp [hx'.ne']
  apply add_le_add le_rfl
  have hr₀ : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz'₀ := hz₀.le.trans hz₁
  have hR₀ := hR.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  change 2*R.card*(C*((z'/scRf N)^2*M)*d) ≤ 512*(C+C)*l^(m+1)*(z/scRf N)^2*M*d
  calc
    _ ≤ 2*(64*l^(m+1))*(C*((2*z/scRf N)^2*M)*d) := by gcongr
    _ = 512*C*l^(m+1)*(z/scRf N)^2*M*d := by ring
    _ ≤ _ := by gcongr; linarith

end ChaosF.Proofs
