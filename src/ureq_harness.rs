//! Standalone verification and differential test crate. Same modules as reflex's lib.rs.
//! This repository is mounted in reflex at cases/ureq-proto-ported; the ReFlex framework
//! files come from the reflex checkout around it (README.md).
#![allow(non_snake_case, unused_imports, unused_macros, dead_code)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
pub mod protocol {
    #[path = "../../../../src/protocol/ghost_log_core.rs"]
    pub mod ghost_log_core;
    #[path = "../../../../src/protocol/ghost_log_local.rs"]
    pub mod ghost_log_local;
    #[path = "../../../../src/protocol/ghost_log_node.rs"]
    pub mod ghost_log_node;
    #[path = "../../../../src/protocol/ghost_log_handle.rs"]
    pub mod ghost_log_handle;
    #[path = "../../../../src/protocol/ghost_log_io.rs"]
    pub mod ghost_log_io;
    pub mod Http1;
}
pub mod ports {
    pub mod ureq;
}
