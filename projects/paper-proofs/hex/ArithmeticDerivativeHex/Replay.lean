module

public import HexECPPTheory.Elab
public meta import HexECPP.Import

/-!
# Verifying the 1309-digit prime in Israel's second example

The four-row example fits the usual tactic. This chain has 151 rows.
Build a separate kernel proof of each step so that no single reduction
has to replay all 440001 modular divisions.
-/

namespace ArithmeticDerivativeHex
open Lean Elab Meta Hex.ECPP

private meta def limits : ImportBudget :=
  { defaultImportBudget with
    maxInputBytes := 420000, maxDigits := 1310, maxRows := 151,
    maxIntegerBits := 4348, maxScalarBits := 4348, maxInverseOps := 9000 }

private meta def replay (cert : Cert) : MetaM Expr := do
  let n := mkRawNatLit cert.subject
  let proof ← match cert with
    | .base _ =>
      pure (mkApp3 (mkConst ``Hex.ECPP.natPrime_of_checkAt) n (reifyCert cert)
        Hex.PrimalityTactic.reflTrue)
    | .step _ a b x y d ws child => do
      let hq ← replay child
      let nat := mkConst ``Nat
      let inverses := ws.foldr (fun z l =>
        mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit z) l)
        (mkApp (mkConst ``List.nil [.zero]) nat)
      pure (mkAppN (mkConst ``Hex.ECPP.natPrime_of_step)
        #[n, mkRawNatLit a, mkRawNatLit b, mkRawNatLit x, mkRawNatLit y, mkRawNatLit d,
          mkRawNatLit child.subject, inverses, hq, Hex.PrimalityTactic.reflTrue])
  let ty := mkApp (mkConst ``Nat.Prime) n
  return mkConst (← mkAuxLemma [] ty proof (cache := false))
termination_by structural cert

elab "israelCertificate%" : term => do
  let source := include_str "487.gp"
  let input ← match parsePari limits source with
    | .error e => throwError "Cannot parse the PARI certificate: {repr e}"
    | .ok parsed => pure parsed
  match convertCounted limits Hex.Nat.defaultPrimeCertBudget (Hex.Rand.ofSeed 0) 200 input with
  | .error e => throwError "PARI conversion failed: {repr e}"
  | .ok (cert, _) => replay cert

end ArithmeticDerivativeHex
