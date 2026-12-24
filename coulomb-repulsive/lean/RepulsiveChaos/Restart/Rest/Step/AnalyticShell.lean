module
public import RepulsiveChaos.Restart.Shells
public import RepulsiveChaos.Restart.Shell.Taylor.LagSymm
public import RepulsiveChaos.Restart.Rest.Step.EndpointBudget
public import RepulsiveChaos.Restart.Rest.Step.ShellCost
public import RepulsiveChaos.Restart.Rest.Step.PairNull

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

set_option maxHeartbeats 600000 in
/-- At a fixed shell, exceptional pairs from shell_taylor can be removed
under the finite product law. The monotone lower cost is obtained from
the same ball/annulus integrands used in shell_taylor. -/
theorem analytic_shell_family (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2) (hCsh : 0<Csh) :
    ∃ B ball small : ℝ,0<B ∧ 1≤ball ∧ 0<small ∧ small≤1 ∧ ∃ N₀ : ℕ,
    ∀ N≥N₀,2≤N → ∀ f : ℝ→Phase→ℝ,RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ→ℝ→Phase→Phase,TransportsReference T pad f φ →
    ∀ t∈Icc 0 T,∀ late : Bool,∀ sh : RestartShell,sh.Valid δ σ N Csh →
      let U := shellU δ N sh.r
      let ell := shellEll δ N late sh.r
      let P := shellPrimitive δ N late sh f φ t
      let I := shellVisit δ N late sh.r ball φ t
      let M := shellTaylorCost δ N late sh ball φ t
      let g := shellGradient δ N late sh f φ t
      0≤U ∧ (N:ℝ)^(-6:ℝ)≤ell ∧ ell≤1 ∧ EndpointAnalytic B U ell P I M ∧
      ∃ Bad : Set (Config N), MeasurableSet Bad ∧ productLaw f t N Bad=0 ∧
        ∀ Z∉Bad,∀ i j : Fin N,j≠i →
          ‖g (Z i) (Z j)‖≤B*(U/ell)*I (Z i) (Z j) ∧
            ∀ e e' : Phase, (‖e‖+‖e'‖)/ell≤small →
              |P (Z i+stepUnscale N e) (Z j+stepUnscale N e')-P (Z i) (Z j)-
                g (Z i) (Z j) e-g (Z j) (Z i) e'|≤B*M (Z i) (Z j) ((‖e‖+‖e'‖)/ell) := by
  by_cases hp : 0<pad
  swap
  · exact ⟨1,1,1,one_pos,le_rfl,one_pos,le_rfl,0,fun N hN hN2 f hf=>(hp hf.pad_pos).elim⟩
  obtain ⟨B,ball,small,hB,hball,hs,hs1,Nt,hTaylor⟩ := shell_taylor δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Np,hNp⟩ := outer_avgTau_eventually δ hδ' (pad/2) (by positivity)
  obtain ⟨Ns,hNs⟩ := shell_scale_facts δ hδ hδ'
  obtain ⟨Ne,hNe⟩ := shell_ell_range δ σ Csh hδ hδ'
  refine ⟨B,ball,small,hB,hball,hs,hs1,max (max Nt Np) (max Ns Ne),?_⟩
  intro N hN hN2 f hf φ hφ t ht late sh hsh U ell P I M g
  obtain ⟨hP,hGrad,hMean,hAnn,hCost,hCostMean,hAE⟩ := hTaylor N (by omega) hN2 f hf φ hφ t ht late sh hsh
  obtain ⟨hD,hR,hCore,hτ,hcore5,hSL,hRL,hLτ,hDL⟩ := hNs N (by omega) late
  obtain ⟨hell0,hell1,_⟩ := hNe N (by omega) late sh hsh
  have hU : 0≤U := by unfold U shellU charge;have := hsh.1;positivity
  have hℓ : 0≤ell := (by positivity : 0≤(N:ℝ)^(-6:ℝ)).trans hell0
  have hLagStart : 0≤lagStart δ N late := by unfold lagStart;split_ifs <;> first | positivity | exact (spacingD_pos (by omega : 0<N)).le.trans hD
  have hLagEnd := hLτ.trans (hNp N (by omega))
  have hLag (u : ℝ) (hu : u∈Icc (lagStart δ N late) (lagEnd δ N late)) : 0≤t+u ∧ t+u≤T+pad/2 := by
    constructor <;> linarith [ht.1,ht.2,hu.1,hu.2,hLagStart,hLagEnd]
  have hAnn' (z z' : Phase) := shell_annulus_mono hφ.1 δ N late sh ball t z z' (by linarith) hsh.1 hℓ hell1
    (by unfold paddedWindow;constructor <;> linarith [hf.T_pos]) (by unfold paddedWindow;constructor <;> linarith [hf.T_pos])
    (by linarith [hf.T_pos]) (stop_padded hf ht) hLag
  have hcost' (z z' : Phase) := shell_cost_mono_lower δ N late sh ball φ t z z' hU (hP z z').1 (hAnn' z z').1 (hAnn' z z').2
  have hSetting : ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh := ⟨hN2,hf,hφ,ht,hsh⟩
  have hA : EndpointAnalytic B U ell P I M := {
    P_symm := shellPrimitive_symm δ σ T pad Cdata cdata Csh N f φ t late sh hSetting
    I_symm := shellVisit_symm δ N late sh.r ball φ t
    M_symm := shellTaylorCost_symm δ N late sh ball φ t
    I_pos := fun z z'=>(hP z z').1
    P_bound := fun z z'=>(hP z z').2.2
    M_nonneg := fun z z' w hw=>(hCost z z' w hw).1
    M_upper := fun z z' w hw=>(hCost z z' w hw).2
    M_lower := fun z z'=>(hcost' z z').2
    M_mono := fun z z'=>(hcost' z z').1 }
  refine ⟨hU,hell0,hell1,hA,?_⟩
  let Ex := {zz : Phase × Phase | ¬ (‖g zz.1 zz.2‖≤B*(U/ell)*I zz.1 zz.2 ∧
    ∀ e e' : Phase, (‖e‖+‖e'‖)/ell≤small →
      |P (zz.1+stepUnscale N e) (zz.2+stepUnscale N e')-P zz.1 zz.2-g zz.1 zz.2 e-g zz.2 zz.1 e'|≤
        B*M zz.1 zz.2 ((‖e‖+‖e'‖)/ell))}
  have hNull : ((markLaw f t).prod (markLaw f t)) Ex=0 := by
    rw [← ae_iff]
    filter_upwards [hAE] with zz hz
    exact hz.2
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t (stop_padded hf ht)).1
  obtain ⟨Bad,hBadm,hBad,hgood⟩ := pairs_avoid_null (N:=N) (markLaw f t) Ex hNull
  refine ⟨Bad,hBadm,hBad,?_⟩
  intro Z hZ i j hij
  exact not_not.mp (hgood Z hZ i j hij.symm)

end RepulsiveChaos.RestartRest
