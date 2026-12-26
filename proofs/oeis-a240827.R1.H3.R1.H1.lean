import OMAReductions.R_oeis_a240827_R1_H3_R1
import Mathlib

/-!
A finite certificate for OEIS A240827. The reduction R1 by @tarnhold
uses a table for the initial segment. Here we extend the check to
indices through 901, storing one entry in each ten-bit slot.
Starting with slot zero, the slots are read from least significant
to most significant. Every used value is checked by the kernel.
-/

private def values : ℕ :=
  0x745ce6d9cd75dd1771c574dcb799c4701b0725d76d9ce691d16f9cc721b273d98775d1721c1699ce655b96f1ce70dcb71dc16e59a7097772dae775b96b9c56cdd6661b56a1bc7059e691b36d9c565dcb685d0655836c5a5721826b1ad731986c1a86b198679a66f19e619bc6edab6618f63d956558763dac72dc56818460d93689ad62da66559f601b6661955a18b665956698d685876499e679ba68592605415f1806d9a86b5ad5f5755c55c5e1686c99566da5635bf5415d571bd63183599a26618858d6e6119860d6c5e56b605565dd816416257d7e5c5945b98f5ad6b54d5c6358c6355a619575a1685ed89595625f96e5993f5296f6319e5f9575595f5d5685a1535ad885b16e4f96f559465296861d6f50555559505456c5656251d56529485296a5b98656d594ed3e4fd3e5ad545893e57d4451149541795196848d5151d405c52c5992451d3d579564e1564e152489565a9404f923561444bd2b4e153501625215c511314814d51d444bd404a8f64c9365d1315413e4a91545d4b5414a4814a5592646cfc4990e4b14b5e1594cd0e4811048cd84bd4b6013046d203e50e481194f1205293048101415203e50f4815d49d1a4351d481144491a475214691e4891746914451104951a475024511044d144292e4451a3d90e449054510c4910542d054210c3e90e41518409064290542cfc420fd411054190f3e4ff3fd083f0f73f104424fc3ecf53fcfc3d8f63fcff3fcf23f0ea3ecf23e4f63dcf93b4f03a8f83bcf03b0f43c0f33a8e73a4f43d8f63b4e13bce03b4d23b4f03c0eb390ec3a4ed38cef39cdb36cdb358d1384e93c4e7394d433ce436cd5324c93c0e7370c3374e639cd4334d5348c22dcd13bcf0344cb360c72fcd8370e5354ca300bd310c336cc7370bd334c7300c730ccc318c0354d1310ab2d4c03a8c0310b7334ba2b8b42e0d8314c12b8b62d8ba2ecba330bc2c8ba2f4c1294ae2a0c6308cd2e8bd28c9c2a49e2d0ae2f8b42c8a527cad264b4250b42b8b12a4a22989f270a8304b424c91258ad288a22acaf2889e25090240902a09f284a2294b7270942107b23ca13008e26c90288922409d25c9020c8d2409420890258972408a2708a2587e2348e21c8d2149421c8a220842188622886204812088620484214841f87b2048320c7b1f87d1e07d1e87e1e07c1d47e1d4781e8781d46e1dc781cc751c87e1b86f1c47e1e06317c751e86d18c711e06919c661c86c1905d1a86418c6018c781b4601806d19060160611805c170601a4651685a158601205d150671805a18061168481244e150541505d1845a1304912c4b12c48158561804b1284814c4c1204513848158521203f0fc48110481144f1104510044108420f43f10841108411103c0e4380e43c0e43f0fc3e0f0330f0330ec310cc350cc3c0d0390c0350b0300a82f0c0350c0300b0310a8280942a09c2d0c03209c240802109024098240902b0902406c21080240842106c1e0701e06c1d0741e0701d0601805018058170601a064120400e04812048120481203c0e0340f03c0f0300b028090200702409024060140400c0200400

private def valAt (m : ℕ) : ℕ := (values >>> (10*m)) % 1024

private def good (m : ℕ) : Prop :=
  if m ≤ 6 then valAt m = m
  else
    let a := valAt (m-3)
    let b := valAt (m-6)
    0 < a ∧ a < m ∧ 0 < b ∧ b < m ∧
    valAt m = valAt (m-a) + valAt (m-b) ∧ (10 ≤ m → valAt m ≤ m)

private instance (m : ℕ) : Decidable (good m) := by
  unfold good
  split <;> infer_instance

private def walk : ℕ → Bool
  | 0 => true
  | m+1 => walk m && decide (good (m+1))

private theorem extract {n : ℕ} (h : walk n = true) (m : ℕ)
    (low : 1 ≤ m) (high : m ≤ n) : good m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [walk, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : m = n+1
    · exact e.symm ▸ h.2
    exact ih h.1 (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem checked : walk 901 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240827_R1_H3_R1.H1 := by
  intro k hk f kl init recu
  have table (m : ℕ) (hm : 1 ≤ m) (ht : m ≤ 3*k+1) : f m = valAt m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have law := extract checked m hm (by omega)
      unfold good at law
      split at law
      · exact (init m hm (by omega)).trans law.symm
      · obtain ⟨a, b, c, d, e, _⟩ := law
        have r := (recu m (by omega) ht).2.2
        rw [ih (m-3) (by omega) (by omega) (by omega),
          ih (m-6) (by omega) (by omega) (by omega)] at r
        rw [r, e]
        exact congrArg₂ (· + ·) (ih _ (by omega) (by omega) (by omega))
          (ih _ (by omega) (by omega) (by omega))
  have le (m : ℕ) (hm : 10 ≤ m) (ht : m ≤ 3*k+1) : f m ≤ m := by
    rw [table m (by omega) ht]
    have law := extract checked m (by omega) (by omega)
    unfold good at law
    rw [if_neg (by omega)] at law
    exact law.2.2.2.2.2 hm
  have left := le (3*k-1) (by omega) (by omega)
  have right := le (3*k-4) (by omega) (by omega)
  omega
