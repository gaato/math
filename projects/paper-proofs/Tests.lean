module

import PaperProofs
import Tests.Pasten
meta import Tests.Audit
meta import Tests.References

run_cmd Tests.audit `PaperProofs [`ArithmeticDerivative, `NumberTheory] Tests.references
