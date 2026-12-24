module
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.SquareInherit
public import ChaosF.Section4.Proofs.PartitionLengths

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6 ChaosF.S7
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false

theorem step_dvv_ge {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ  →  Config N)
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z)
    (ha : 0 ≤ L.I.a) (hab : L.I.a ≤ L.I.b) (hb : L.I.b ≤ F.E.T) (i : Fin N) :
    ∀ back u, u ∈ Icc L.I.a L.I.b  →  ‖L.I.dev F.E Z back u i‖ ≤ dvv F L Z i := by
  have hwin (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [ha,hu.1,hE.data.pad_pos],by linarith [hb,hu.2,hE.data.pad_pos]⟩
  have hZ : ContinuousOn (fun u => Z u i) (Icc L.I.a L.I.b) :=
    fun u _ => ((continuous_apply i).continuousAt.comp (hsol.2 u).continuousAt).continuousWithinAt
  have hRef (back : Bool) : ContinuousOn (fun u => L.I.ref F.E Z back u i) (Icc L.I.a L.I.b) := by
    have hs : L.I.from' back ∈ Icc L.I.a L.I.b := by cases back <;> simp [Step.from',hab]
    intro u hu
    exact (hE.flow.deriv _ (hwin _ hs) u (hwin _ hu) _).continuousAt.continuousWithinAt
  have hdev (back : Bool) : ContinuousOn (fun u => ‖L.I.dev F.E Z back u i‖) (Icc L.I.a L.I.b) := by
    unfold Step.dev
    have hdiff := hZ.sub (hRef back)
    have h1 : ContinuousOn (fun u => (Z u i).1-(L.I.ref F.E Z back u i).1) (Icc L.I.a L.I.b) := hZ.fst.sub (hRef back).fst
    have h2 : ContinuousOn (fun u => (Z u i).2-(L.I.ref F.E Z back u i).2) (Icc L.I.a L.I.b) := hZ.snd.sub (hRef back).snd
    exact ((h1.const_smul L.I.h⁻¹).prodMk h2).norm
  obtain ⟨m₀,hm₀⟩ := (isCompact_Icc.image_of_continuousOn (hdev false)).bddAbove
  obtain ⟨m₁,hm₁⟩ := (isCompact_Icc.image_of_continuousOn (hdev true)).bddAbove
  have hbdd : BddAbove ((fun p : Bool  ×  ℝ => ‖L.I.dev F.E Z p.1 p.2 i‖) '' {p | p.2 ∈ Icc L.I.a L.I.b}) := by
    refine ⟨max m₀ m₁,?_⟩
    rintro _ ⟨⟨back,u⟩,hu,rfl⟩
    cases back
    · exact (hm₀ ⟨u,hu,rfl⟩).trans (le_max_left _ _)
    · exact (hm₁ ⟨u,hu,rfl⟩).trans (le_max_right _ _)
  intro back u hu
  unfold dvv
  exact le_csSup hbdd ⟨(back,u),hu,rfl⟩

theorem err_le_dvv_proof (P : Prof) (Bs : ℕ  →  ℝ) (T pad Cf cf : ℝ) (χ : ℝ  →  ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) :
    AlongList P Bs T pad Cf cf χ fun {N} F L Z U Λ₂ _ S =>
      L.InnerL  →  (∀ i t, U i t = 0)  →  ∀ i  ∈  S, err F L Z U i  ≤  Λ₂ * dvv F L Z i := by
  intro c₀ Cl ml m₁ hc₀
  let C := 1 + Real.exp (max 1 Cf)
  refine ⟨C,by dsimp [C]; positivity,0,2,?_⟩
  intro F N L Z U S₀ S κ c Λ Λ₁ hc hN hsetup hdata hinner hU i hi
  have hsf := hsetup false
  have hE := hsf.env
  have ht := hsf.time
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have ha : 0 ≤ L.I.a := hsf.ok.start.trans hdata.ok.start
  have hab := hdata.ok.order
  have hbT : L.I.b ≤ T := hdata.ok.suffix.trans (hdata.ok.stop.trans (by simpa [ht] using hsf.ok.stop))
  have hsuf := hdata.ok.suffix
  have hsufT : L.T' ≤ T := hdata.ok.stop.trans (by simpa [ht] using hsf.ok.stop)
  have hh : 0 < L.I.h := by rw [hinner.1,scH]; exact powScale_pos _ (by omega)
  have hℓ : 0 < L.ℓ := by rw [hinner.2.2.1,sch1]; exact powScale_pos _ (by omega)
  have hhle : L.I.h ≤ L.ℓ := by
    rw [hinner.1,hinner.2.2.1,scH,sch1,powScale,powScale]
    exact Real.rpow_le_rpow_of_exponent_le hn (by unfold eta; norm_num)
  have hℓ1 : L.ℓ ≤ 1 := by
    rw [hinner.2.2.1,sch1,powScale]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by unfold eta; norm_num : ((-219583:ℤ):ℝ)*eta ≤ 0)).trans_eq (Real.rpow_zero _)
  have hh1 : L.I.h ≤ 1 := hhle.trans hℓ1
  have hdvv := step_dvv_ge F L Z pad Cf cf hE hdata.sol ha hab (by simpa [ht] using hbT) i false L.I.b ⟨hab,le_rfl⟩
  let δ := dvv F L Z i
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdvv
  let z₁ := Z L.I.b i
  let z₂ := F.E.φ L.I.b L.I.a (Z L.I.a i)
  have hpos : ‖z₁.1-z₂.1‖ ≤ L.I.h*δ := by
    have h := (norm_fst_le (L.I.dev F.E Z false L.I.b i)).trans hdvv
    change ‖L.I.h⁻¹ • (z₁.1-z₂.1)‖ ≤ δ at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ L.I.h⁻¹),←div_eq_inv_mul] at h
    exact (div_le_iff₀ hh).mp h |>.trans_eq (by ring)
  have hvel : ‖z₁.2-z₂.2‖ ≤ δ := (norm_snd_le (L.I.dev F.E Z false L.I.b i)).trans hdvv
  have hphase : ‖z₁-z₂‖ ≤ δ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    exact max_le (hpos.trans (mul_le_of_le_one_left hδ hh1)) hvel
  have hb0 : 0 ≤ L.I.b := ha.trans hab
  have hwin (u : ℝ) (hu : u ∈ Icc 0 T) : u ∈ paddedWindow F.E.T pad := by
    rw [ht]
    exact ⟨by linarith [hE.data.pad_pos,hu.1],by linarith [hE.data.pad_pos,hu.2]⟩
  have hpoint (u : ℝ) (hu : u ∈ Icc L.I.b L.T') :
      ‖(F.path L.I.b (Z L.I.b) i u).1-((F.path L.I.a (Z L.I.a) i u).1 + U i u)‖ ≤ L.ℓ*(C*δ) := by
    have huT : u ∈ Icc 0 T := ⟨hb0.trans hu.1,hu.2.trans hsufT⟩
    have hdiff : |u-L.I.b| ≤ L.ℓ := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2,hdata.ok.suffix_len,hab]
    have hprop := reference_position_propagation T pad Cf cf F.E hE ht L.I.b u ⟨hb0,hbT⟩ huT z₁ z₂
    have heq : F.E.φ u L.I.b z₂=F.E.φ u L.I.a (Z L.I.a i) :=
      hE.flow.comp u (hwin u huT) L.I.b (hwin _ ⟨hb0,hbT⟩) L.I.a (hwin _ ⟨ha,hab.trans hbT⟩) _
    rw [heq] at hprop
    rw [hU i u,add_zero]
    change ‖(F.E.φ u L.I.b z₁).1-(F.E.φ u L.I.a (Z L.I.a i)).1‖ ≤ _
    refine hprop.trans ?_
    have hK : 0 ≤ max 1 Cf := (by norm_num : 0 ≤ (1:ℝ)).trans (le_max_left _ _)
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdiff.trans hℓ1) hK)
    rw [mul_one] at hexp
    calc
      _  ≤  L.I.h*δ+δ * Real.exp (max 1 Cf)*L.ℓ :=
        add_le_add hpos (mul_le_mul (mul_le_mul hphase hexp (by positivity) hδ) hdiff (abs_nonneg _) (by positivity))
      _  ≤  L.ℓ*δ+δ * Real.exp (max 1 Cf)*L.ℓ := by gcongr
      _ = _ := by dsimp [C]; ring
  have hsSup : sSup ((fun u => ‖(F.path L.I.b (Z L.I.b) i u).1-((F.path L.I.a (Z L.I.a) i u).1 + U i u)‖) '' Icc L.I.b L.T')  ≤  L.ℓ*(C*δ) := by
    apply csSup_le
    · exact Set.image_nonempty.mpr ⟨L.I.b,le_rfl,hsuf⟩
    · rintro _ ⟨u,hu,rfl⟩; exact hpoint u hu
  calc
    err F L Z U i  ≤  L.ℓ⁻¹*(L.ℓ*(C*δ)) := mul_le_mul_of_nonneg_left hsSup (by positivity)
    _ = C*δ := by rw [←mul_assoc,inv_mul_cancel₀ hℓ.ne',one_mul]
    _ = _ := by simp [δ]

end ChaosF.Proofs
