/- Umbrella import: the shared std/core spec library of the openmls-full proofs.

- `Std/Iter`, `Std/Adapters`, `Std/Consumers`: iterator framework (`Yields`, adapters, consumers, collect);
- `Std/Vec`, `Std/Option`, `Std/Result`, `Std/Cmp`: `Vec`/slice, `Option`, `Result` and `?`, comparisons;
- `Std/Collections`, `Std/Time`: collection and clock models and their specs, instance-totality
  hypotheses (`EqTotal`, `OrdTotal`, `DefaultTotal`, ...);
- `Std/Triple`: triples to `ok` equations and back, `loop` panic freedom from a measure;
- `Std/Finite`: finite iterators (`IterFin`, `IterY`, `Keeps`, `PeekYields`) and the consumer specs
  stated with them;
- `Std/Models`: specs of dependency items (logging off, `Ciphersuite` models, `VLBytes`, ...).
`Std/TlsCodec` (conditional `Vec<T>::tls_serialized_len`) is not imported here: it brings TlsCodec's
`PanicFreedom` spec set, which only the codec proofs import.

Everything is proved (no `axiom`, no `sorry`) except what `Std/Collections` and `Std/Time` declare. -/
import OpenmlsFull.Verification.Std.Iter
import OpenmlsFull.Verification.Std.Adapters
import OpenmlsFull.Verification.Std.Consumers
import OpenmlsFull.Verification.Std.Vec
import OpenmlsFull.Verification.Std.Option
import OpenmlsFull.Verification.Std.Result
import OpenmlsFull.Verification.Std.Cmp
import OpenmlsFull.Verification.Std.Collections
import OpenmlsFull.Verification.Std.Time
import OpenmlsFull.Verification.Std.Triple
import OpenmlsFull.Verification.Std.Finite
import OpenmlsFull.Verification.Std.Models
